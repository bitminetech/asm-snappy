import SnappyProofs.FrameCompress.ARM64Schedule
import SnappyProofs.FrameCompress.ARM64Scalar

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)

private def cursor (s : State) : Addr := s.readReg64 .x22 + 24#64

private def put (s : State) (width : MemWidth) (amount : Addr) : State :=
  let address := s.readReg64 .x24
  let memory := s.mem.writeSized width address (s.readReg64 .x9)
  assign (s.setMem memory) .x24 (address + amount)

private theorem putX64 (base : Addr) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x24) 8 = true) :
    (program base).evalInst (.str .X64 .x9 (.PostIndex .x24 8#64)) s = put s .X64 8#64 := by
  change s.mem.canWrite (s.regs.regs 24#5) 8 = true at writable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg64, State.setMem, State.advancePC,
    RegFile.read, RegFile.write, MemWidth.bytes, writable, put, assign]

private theorem putH16 (base : Addr) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x24) 2 = true) :
    (program base).evalInst (.str .H16 .x9 (.PostIndex .x24 2#64)) s = put s .H16 2#64 := by
  change s.mem.canWrite (s.regs.regs 24#5) 2 = true at writable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg64, State.setMem, State.advancePC,
    RegFile.read, RegFile.write, MemWidth.bytes, writable, put, assign]

private theorem move64 (base : Addr) (s : State) (r : Reg) (imm : BitVec 16) (shift : Nat) :
    (program base).evalInst (.moveWide .W64 .MOVZ r imm shift) s =
      assign s r ((imm.zeroExtend 64) <<< shift) := by
  simp [Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg, assign]

private theorem keep64 (base : Addr) (s : State) (r : Reg) (imm : BitVec 16) (shift : Nat) :
    (program base).evalInst (.moveWide .W64 .MOVK r imm shift) s =
      assign s r ((s.readReg64 r &&& ~~~(65535#64 <<< shift)) ||| (imm.zeroExtend 64 <<< shift)) := by
  simp [Program.evalInst, execInstWithSvc, execMoveWide, State.readReg, State.writeReg, assign]

private theorem move32 (base : Addr) (s : State) (r : Reg) (imm : BitVec 16) :
    (program base).evalInst (.moveWide .W32 .MOVZ r imm 0) s =
      assign s r (imm.zeroExtend 64) := by
  simp [Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg,
    assign, BitVec.setWidth_setWidth]

structure IdentifierWritten (base : Addr) (before after : State) : Prop where
  pc : after.pc = base + 152#64
  mem : after.mem = (before.mem.write64 (cursor before) 0x50614e73000006ff#64).writeSized
    .H16 (cursor before + 8#64) 0x5970#64
  output : after.readReg64 .x24 = cursor before + 10#64
  scratch : after.readReg64 .x26 = before.readReg64 .x21 + 32776#64
  position : after.readReg64 .x23 = 0
  live : after.status = before.status
  stack : after.sp = before.sp
  loaded : Loaded base after.mem
  registers : ∀ i : BitVec 5, i ≠ 9#5 → i ≠ 23#5 → i ≠ 24#5 → i ≠ 26#5 →
    after.readReg64 (.gpr i) = before.readReg64 (.gpr i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem replay_identifier_observed {base : Addr} {s : State}
    (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 108#64)
    (firstWrite : s.mem.canWrite (cursor s) 8 = true)
    (secondWrite : (s.mem.write64 (cursor s) 0x50614e73000006ff#64).canWrite (cursor s + 8#64) 2 = true)
    (wordLoaded : Loaded base (s.mem.write64 (cursor s) 0x50614e73000006ff#64))
    (tailLoaded : Loaded base ((s.mem.write64 (cursor s) 0x50614e73000006ff#64).writeSized
          .H16 (cursor s + 8#64) 0x5970#64)) :
    ∃ finish, LocalPath base 11 (Schedule.identifier base (cursor s)) s finish ∧ IdentifierWritten base s finish := by
  let a := assign s .x24 (cursor s)
  let b := assign a .x9 0x06ff#64
  let c := assign b .x9 0x06ff#64
  let d := assign c .x9 0x00004e73000006ff#64
  let e := assign d .x9 0x50614e73000006ff#64
  let f := put e .X64 8#64
  let g := assign f .x9 0x5970#64
  let h := put g .H16 2#64
  let i := assign h .x26 32776#64
  let j := assign i .x26 (s.readReg64 .x21 + 32776#64)
  let k := assign j .x23 0
  have pcA : a.pc = base + 112#64 := by simp [a, assignPC, pc, BitVec.add_assoc]
  have pcB : b.pc = base + 116#64 := by simp [b, assignPC, pcA, BitVec.add_assoc]
  have pcC : c.pc = base + 120#64 := by simp [c, assignPC, pcB, BitVec.add_assoc]
  have pcD : d.pc = base + 124#64 := by simp [d, assignPC, pcC, BitVec.add_assoc]
  have pcE : e.pc = base + 128#64 := by simp [e, assignPC, pcD, BitVec.add_assoc]
  have pcF : f.pc = base + 132#64 := by simp [f, put, assignPC, State.setMem, pcE, BitVec.add_assoc]
  have pcG : g.pc = base + 136#64 := by simp [g, assignPC, pcF, BitVec.add_assoc]
  have pcH : h.pc = base + 140#64 := by simp [h, put, assignPC, State.setMem, pcG, BitVec.add_assoc]
  have pcI : i.pc = base + 144#64 := by simp [i, assignPC, pcH, BitVec.add_assoc]
  have pcJ : j.pc = base + 148#64 := by simp [j, assignPC, pcI, BitVec.add_assoc]
  have wordMemory : f.mem = s.mem.write64 (cursor s) 0x50614e73000006ff#64 := by rfl
  have tailMemory : h.mem = (s.mem.write64 (cursor s) 0x50614e73000006ff#64).writeSized
      .H16 (cursor s + 8#64) 0x5970#64 := by rfl
  have actualA := LocalPath.one ⟨27, by decide⟩ pc (by decide +kernel) image running
    (evalAddImmediate base s .x24 .x22 24)
  have actualB := LocalPath.one ⟨28, by decide⟩ pcA (by decide +kernel) image running
    (show (program base).evalInst (.moveWide .W64 .MOVZ .x9 0x06ff#16 0) a = b by rw [move64]; rfl)
  have actualC := LocalPath.one ⟨29, by decide⟩ pcB (by decide +kernel) image running
    (show (program base).evalInst (.moveWide .W64 .MOVK .x9 0 16) b = c by
      have current : b.readReg64 .x9 = 0x06ff#64 := by
        simp [b, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]
      rw [keep64, current]
      rfl)
  have actualD := LocalPath.one ⟨30, by decide⟩ pcC (by decide +kernel) image running
    (show (program base).evalInst (.moveWide .W64 .MOVK .x9 0x4e73#16 32) c = d by
      have current : c.readReg64 .x9 = 0x06ff#64 := by
        simp [c, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]
      rw [keep64, current]
      rfl)
  have actualE := LocalPath.one ⟨31, by decide⟩ pcD (by decide +kernel) image running
    (show (program base).evalInst (.moveWide .W64 .MOVK .x9 0x5061#16 48) d = e by
      have current : d.readReg64 .x9 = 0x00004e73000006ff#64 := by
        simp [d, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]
      rw [keep64, current]
      rfl)
  have actualF := LocalPath.one ⟨32, by decide⟩ pcE (by decide +kernel) image running
    (putX64 base e firstWrite)
  have actualG := LocalPath.one ⟨33, by decide⟩ pcF (by decide +kernel) (wordMemory ▸ wordLoaded) running
    (show (program base).evalInst (.moveWide .W32 .MOVZ .x9 0x5970#16 0) f = g by rw [move32]; rfl)
  have actualH := LocalPath.one ⟨34, by decide⟩ pcG (by decide +kernel) (wordMemory ▸ wordLoaded) running
    (putH16 base g secondWrite)
  have actualI := LocalPath.one ⟨35, by decide⟩ pcH (by decide +kernel) (tailMemory ▸ tailLoaded) running
    (show (program base).evalInst (.moveWide .W64 .MOVZ .x26 0x8008#16 0) h = i by rw [move64]; rfl)
  have actualJ := LocalPath.one ⟨36, by decide⟩ pcI (by decide +kernel) (tailMemory ▸ tailLoaded) running
    (evalAdd base i .x26 .x21 .x26)
  have actualK := LocalPath.one ⟨37, by decide⟩ pcJ (by decide +kernel) (tailMemory ▸ tailLoaded) running
    (show (program base).evalInst (.moveWide .W64 .MOVZ .x23 0 0) j = k by rw [move64]; rfl)
  have path := (((((((((actualA.append actualB).append actualC).append actualD).append actualE).append
    actualF).append actualG).append actualH).append actualI).append actualJ).append actualK
  have firstAddress : e.readReg64 .x24 = cursor s := rfl
  have secondAddress : g.readReg64 .x24 = cursor s + 8#64 := rfl
  refine ⟨k, ?_, ⟨?_, tailMemory, ?_, ?_, rfl, rfl, rfl, tailMemory ▸ tailLoaded, ?_⟩⟩
  · simpa [Schedule.identifier, Schedule.control, Schedule.fetch, Schedule.write, instructionAccess,
      Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, firstAddress, secondAddress,
      pc, pcA, pcB, pcC, pcD, pcE, pcF, pcG, pcH, pcI, pcJ] using path
  · simp [k, assignPC, pcJ, BitVec.add_assoc]
  · change cursor s + 8#64 + 2#64 = cursor s + 10#64
    simp [BitVec.add_assoc]
  · simp [k, j, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]
  · intro reg a9 a23 a24 a26
    simp [k, j, i, h, g, f, e, d, c, b, a, assign, put, State.writeReg64, State.readReg64,
      State.advancePC, State.setMem, RegFile.read, RegFile.write, a9, a23, a24, a26]

theorem replay_identifier {base : Addr} {s : State}
    (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 108#64)
    (firstWrite : s.mem.canWrite (cursor s) 8 = true)
    (secondWrite : (s.mem.write64 (cursor s) 0x50614e73000006ff#64).canWrite (cursor s + 8#64) 2 = true)
    (wordLoaded : Loaded base (s.mem.write64 (cursor s) 0x50614e73000006ff#64))
    (tailLoaded : Loaded base ((s.mem.write64 (cursor s) 0x50614e73000006ff#64).writeSized
          .H16 (cursor s + 8#64) 0x5970#64)) :
    ∃ finish trace, LocalPath base 11 trace s finish ∧ IdentifierWritten base s finish := by
  obtain ⟨finish, path, facts⟩ := replay_identifier_observed image running pc firstWrite secondWrite wordLoaded tailLoaded
  exact ⟨finish, _, path, facts⟩

end Snappy.FrameCompress.ARM64
