import SnappyProofs.Compress.ARM64ChunkSpan
import SnappyProofs.Compress.ARM64Epilogue

namespace Snappy.Compress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (savePair store_pair)

theorem eval_sub_imm (base : Addr) (s : State) (target source : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .SUB target source imm false) s =
      assign s target (s.readReg64 source - imm.zeroExtend 64) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg, State.readReg64, eval_sub_result, assign]

structure Published (base : Addr) (before after : State) : Prop where
  pc : after.pc = restoreEntry base
  mem : after.mem =
    (before.mem.write64 (before.readReg64 .x22 + 8#64) 24#64).write64 (before.readReg64 .x22 + 16#64)
      (before.mem.read64 (blockCursorSlot before) - before.readReg64 .x22 - 24#64)
  success : after.readReg64 .x0 = 0#64
  stack : after.sp = before.sp
  live : after.status = before.status

theorem replay_publish {base : Addr} {s : State} (loaded : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 212#64) (align : s.spAligned = true)
    (cursorGrant : s.mem.canRead (blockCursorSlot s) 8 = true)
    (offsetGrant : s.mem.canWrite (s.readReg64 .x22 + 8#64) 8 = true)
    (lengthGrant : s.mem.canWrite (s.readReg64 .x22 + 16#64) 8 = true)
    (codeSeparate : ∀ (site : Fin Image.arm64Words.length) lane, lane < 4 →
      ∀ i < 16, base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠
        (s.readReg64 .x22 + 8#64) + BitVec.ofNat 64 i) :
    ∃ after trace, WrapperSteps base 7 trace s after ∧ Published base s after ∧ trace = publishSchedule base s.sp (s.readReg64 .x22) := by
  let cursor := s.mem.read64 (blockCursorSlot s)
  let serializedSize := cursor - s.readReg64 .x22 - 24#64
  let a := assign s .x9 cursor
  let b := assign a .x9 (cursor - s.readReg64 .x22)
  let c := assign b .x9 serializedSize
  let d := assign c .x10 24#64
  let e := (d.setMem ((s.mem.write64 (s.readReg64 .x22 + 8#64) 24#64).write64
    (s.readReg64 .x22 + 16#64) serializedSize)).advancePC
  let f := assign e .x0 0#64
  let after := f.setPC (restoreEntry base)
  have atA : a.pc = base + 216#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have atB : b.pc = base + 220#64 := by rw [assignPC, atA, BitVec.add_assoc]; rfl
  have atC : c.pc = base + 224#64 := by rw [assignPC, atB, BitVec.add_assoc]; rfl
  have atD : d.pc = base + 228#64 := by rw [assignPC, atC, BitVec.add_assoc]; rfl
  have atE : e.pc = base + 232#64 := by simp [e, State.setMem, State.advancePC, atD, BitVec.add_assoc]
  have atF : f.pc = base + 236#64 := by rw [assignPC, atE, BitVec.add_assoc]; rfl
  have cursorStep := WrapperSteps.oneAs (t := a) ⟨53, by decide⟩ pc (by decide +kernel) loaded running
    (eval_load base s .x9 .sp 96#64 (fun _ => align) cursorGrant)
  have subtractBase := WrapperSteps.oneAs (t := b) ⟨54, by decide⟩ atA (by decide +kernel) loaded running
    (show (program base).evalInst (.addSubShift .W64 .SUB .x9 .x9 .x22 .LSL 0) a = b by
      simp [b, a, eval_sub, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write])
  have subtractHeader := WrapperSteps.oneAs (t := c) ⟨55, by decide⟩ atB (by decide +kernel) loaded running
    (show (program base).evalInst (.addSubImm .W64 .SUB .x9 .x9 24 false) b = c by
      simp [c, b, serializedSize, eval_sub_imm, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write])
  have header := WrapperSteps.oneAs (t := d) ⟨56, by decide⟩ atC (by decide +kernel) loaded running
    (eval_constant base c .x10 24 0)
  have target : d.readReg64 .x22 = s.readReg64 .x22 :=
    (assignOther c _ (by decide)).trans ((assignOther b _ (by decide)).trans
      ((assignOther a _ (by decide)).trans (assignOther s _ (by decide))))
  have publish : (program base).evalInst (.stp .W64 .x10 .x9 (.Offset .x22 8#64)) d = e := by
    have writable0 : d.mem.canWrite (s.regs.read 22#5 + 8#64) 8 = true := offsetGrant
    have writable1 : d.mem.canWrite (s.regs.read 22#5 + 16#64) 8 = true := lengthGrant
    have contents : d.readReg64 .x10 = 24#64 ∧ d.readReg64 .x9 = serializedSize := by
      simp [d, c, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]
    simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, State.readReg64, Memory.writeSized, MemWidth.bytes] at ⊢
    simp [writable0, writable1, e, BitVec.add_assoc,
      show d.regs.read 22#5 = s.regs.read 22#5 from target,
      show d.regs.read 10#5 = 24#64 from contents.1, show d.regs.read 9#5 = serializedSize from contents.2]
    rfl
  have stores := WrapperSteps.oneAs (t := e) ⟨57, by decide⟩ atD (by decide +kernel) loaded running publish
  have stillLoaded : Loaded base e.mem := by
    refine loaded_of_cells loaded (fun p => (SnappyProofs.ARM64Memory.write64_perm _ _ p _).trans
      (SnappyProofs.ARM64Memory.write64_perm _ _ p _)) ?_
    intro site lane inside
    apply Eq.trans (SnappyProofs.ARM64Memory.write64_cells_outside _ _ _ _ ?_)
      (SnappyProofs.ARM64Memory.write64_cells_outside _ _ _ _ (fun i within => codeSeparate site lane inside i (by omega)))
    intro i within
    have apart := codeSeparate site lane inside (8 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc (s.readReg64 .x22 + 8#64),
      BitVec.add_assoc (s.readReg64 .x22) 8#64 8#64, show (8#64 + 8#64) = 16#64 by rfl] at apart
    exact apart
  have success := WrapperSteps.oneAs (t := f) ⟨58, by decide⟩ atE (by decide +kernel) stillLoaded running
    (eval_constant base e .x0 0 0)
  have jump := WrapperSteps.oneAs (t := after) ⟨59, by decide⟩ atF (by decide +kernel) stillLoaded running
    (show (program base).evalInst (.b 16#64) f = after by
      simp [Program.evalInst, execInstWithSvc, after, atF, restoreEntry, BitVec.add_assoc])
  refine ⟨after, _, (((((cursorStep.append subtractBase).append subtractHeader).append header).append stores).append
    success).append jump, ⟨rfl, rfl, ?_, rfl, rfl⟩, ?_⟩
  · simp [after, f, assign, State.setPC, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · simp [instructionAccess, publishSchedule, fetchAt, readsAt, writesAt, evalAddrMode, pc, atA, atB, atC, atD,
      atE, atF, show d.regs.read 22#5 = s.regs.read 22#5 from target, State.readReg64, show (RegWidth.W64 == RegWidth.W32) = false by decide +kernel, BitVec.add_assoc]

end Snappy.Compress.ARM64
