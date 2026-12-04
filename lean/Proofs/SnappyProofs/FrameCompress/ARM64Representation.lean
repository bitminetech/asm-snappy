import SnappyProofs.FrameCompress.ARM64Varint
import SnappyProofs.FrameCompress.ARM64ChunkGate

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (subtract_word subtract_carry)

def compressedLength (s : State) : Addr :=
  s.mem.read64 (blockCursorSlot s) - s.readReg64 .x26

def compressedThreshold (s : State) : Addr :=
  s.readReg64 .x25 - (s.readReg64 .x25 >>> 3)

private theorem getCursor (base : Addr) (s : State) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (blockCursorSlot s) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false .x9 (.Offset .sp 120#64)) s =
      assign s .x9 (s.mem.read64 (blockCursorSlot s)) := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, blockCursorSlot, State.readReg64, State.writeReg, assign, Memory.readSized,
    MemWidth.bytes, aligned, show s.mem.canRead (s.sp + 120#64) 8 = true from readable]

private theorem getChecksum (base : Addr) (s : State) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (checksumAt s) 4 = true) :
    (program base).evalInst (.ldr .W32 .W32 false .x11 (.Offset .sp 112#64)) s =
      assign s .x11 ((s.mem.read32 (checksumAt s)).zeroExtend 64) := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, checksumAt, State.readReg64, State.writeReg, assign,
    Memory.readSized, MemWidth.bytes, aligned, show s.mem.canRead (s.sp + 112#64) 4 = true from readable]

private theorem evalLength (base : Addr) (s : State) :
    (program base).evalInst (.addSubShift .W64 .SUB .x9 .x9 .x26 .LSL 0) s =
      assign s .x9 (s.readReg64 .x9 - s.readReg64 .x26) := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, assign, subtract_word]

private theorem evalThreshold (base : Addr) (s : State) :
    (program base).evalInst (.addSubShift .W64 .SUB .x10 .x25 .x25 .LSR 3) s =
      assign s .x10 (compressedThreshold s) := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, assign, subtract_word, compressedThreshold]

structure Representation (base : Addr) (before after : State) : Prop where
  pc : after.pc = (if (compressedLength before).toNat < (compressedThreshold before).toNat
    then base + 276#64 else base + 344#64)
  length : after.readReg64 .x9 = compressedLength before
  checksum : after.readReg64 .x11 = (before.mem.read32 (checksumAt before)).zeroExtend 64
  mem : after.mem = before.mem
  live : after.status = before.status
  sp : after.sp = before.sp
  registers : ∀ i : BitVec 5, i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 →
    after.readReg64 (.gpr i) = before.readReg64 (.gpr i)

theorem replay_representation_observed {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 252#64) (aligned : s.spAligned = true)
    (cursorRead : s.mem.canRead (blockCursorSlot s) 8 = true)
    (checksumRead : s.mem.canRead (checksumAt s) 4 = true) :
    ∃ finish, LocalPath base 6 (Schedule.representation base s.sp) s finish ∧ Representation base s finish := by
  let a := assign s .x9 (s.mem.read64 (blockCursorSlot s))
  let b := assign a .x9 (compressedLength s)
  let c := assign b .x10 (compressedThreshold s)
  let d := assign c .x11 ((s.mem.read32 (checksumAt s)).zeroExtend 64)
  let e := compare d .xzr .x9 (d.readReg64 .x10)
  let finish := e.setPC (if (compressedLength s).toNat < (compressedThreshold s).toNat
    then base + 276#64 else base + 344#64)
  have pcA : a.pc = base + 256#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have pcB : b.pc = base + 260#64 := by rw [assignPC, pcA, BitVec.add_assoc]; rfl
  have pcC : c.pc = base + 264#64 := by rw [assignPC, pcB, BitVec.add_assoc]; rfl
  have pcD : d.pc = base + 268#64 := by rw [assignPC, pcC, BitVec.add_assoc]; rfl
  have pcE : e.pc = base + 272#64 := by
    simp [e, compare, State.writeReg64, State.setPState, State.advancePC, pcD, BitVec.add_assoc]
  have length : d.readReg64 .x9 = compressedLength s := by
    simp [d, c, b, assign, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have threshold : d.readReg64 .x10 = compressedThreshold s := by
    simp [d, c, assign, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have carry : e.pstate.c = decide ((compressedThreshold s).toNat ≤ (compressedLength s).toNat) := by
    change (AddWithCarry64 (d.readReg64 .x9) (~~~d.readReg64 .x10) true).2.c = _
    rw [subtract_carry, length, threshold]
  have first := LocalPath.one ⟨63, by decide⟩ pc (by decide +kernel) image running (getCursor base s aligned cursorRead)
  have second := LocalPath.one ⟨64, by decide⟩ pcA (by decide +kernel) image running
    (show (program base).evalInst (.addSubShift .W64 .SUB .x9 .x9 .x26 .LSL 0) a = b by
      rw [evalLength]
      simp [a, b, compressedLength, assign, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write])
  have third := LocalPath.one ⟨65, by decide⟩ pcB (by decide +kernel) image running
    (show (program base).evalInst (.addSubShift .W64 .SUB .x10 .x25 .x25 .LSR 3) b = c by
      rw [evalThreshold]
      simp [c, b, a, compressedThreshold, assign, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write])
  have fourth := LocalPath.one ⟨66, by decide⟩ pcC (by decide +kernel) image running
    (getChecksum base c aligned checksumRead)
  have fifth := LocalPath.one ⟨67, by decide⟩ pcD (by decide +kernel) image running (evalCompare base d .x9 .x10)
  have sixth := LocalPath.one ⟨68, by decide⟩ pcE (by decide +kernel) image running
    (show (program base).evalInst (.bCond .CS 72#64) e = finish by
      by_cases small : (compressedLength s).toNat < (compressedThreshold s).toNat
      · simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, State.advancePC,
          finish, pcE, carry, small, Nat.not_le.mpr small, BitVec.add_assoc]
      · simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, finish,
          pcE, carry, small, Nat.le_of_not_gt small, BitVec.add_assoc])
  have path := ((((first.append second).append third).append fourth).append fifth).append sixth
  have frame : c.sp = s.sp := rfl
  refine ⟨finish, ?_, ⟨rfl, length, ?_, rfl, rfl, rfl, ?_⟩⟩
  · simpa [Schedule.representation, Schedule.fetch, Schedule.read, instructionAccess,
      Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, pc, pcA, pcB, pcC, pcD, pcE,
      frame, State.readReg64] using path
  · change d.readReg64 .x11 = _
    simp [d, assign, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  · intro i count tag digest
    change d.readReg64 (.gpr i) = s.readReg64 (.gpr i)
    exact (assignOther c _ digest).trans ((assignOther b _ tag).trans
      ((assignOther a _ count).trans (assignOther s _ count)))

theorem replay_representation {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 252#64) (aligned : s.spAligned = true)
    (cursorRead : s.mem.canRead (blockCursorSlot s) 8 = true)
    (checksumRead : s.mem.canRead (checksumAt s) 4 = true) :
    ∃ finish trace, LocalPath base 6 trace s finish ∧ Representation base s finish := by
  obtain ⟨finish, path, fields⟩ := replay_representation_observed image running pc aligned cursorRead checksumRead
  exact ⟨finish, _, path, fields⟩

end Snappy.FrameCompress.ARM64
