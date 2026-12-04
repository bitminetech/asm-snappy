import SnappyProofs.FrameCompress.ARM64Return

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (subtract_word)

def framedLengthWord (s : State) : Addr :=
  s.readReg64 .x24 - s.readReg64 .x22 - 24#64

def publishedMemory (s : State) : Memory :=
  (s.mem.write64 (s.readReg64 .x22 + 8#64) 24#64).write64 (s.readReg64 .x22 + 16#64) (framedLengthWord s)

private def writeHeader (s : State) : State :=
  let address := s.readReg64 .x22 + 8#64
  (s.setMem ((s.mem.write64 address (s.readReg64 .x10)).write64
    (address + 8#64) (s.readReg64 .x9))).advancePC

private theorem evalHeader (base : Addr) (s : State)
    (lo : s.mem.canWrite (s.readReg64 .x22 + 8#64) 8 = true)
    (hi : s.mem.canWrite (s.readReg64 .x22 + 16#64) 8 = true) :
    (program base).evalInst (.stp .W64 .x10 .x9 (.Offset .x22 8#64)) s = writeHeader s := by
  change s.mem.canWrite (s.regs.regs 22#5 + 8#64) 8 = true at lo
  change s.mem.canWrite (s.regs.regs 22#5 + 16#64) 8 = true at hi
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, writeHeader, Memory.writeSized, State.readReg64, RegFile.read, State.setMem, State.advancePC,
    BitVec.add_assoc, lo, hi]

theorem replay_publish_observed {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 424#64)
    (lo : s.mem.canWrite (s.readReg64 .x22 + 8#64) 8 = true)
    (hi : s.mem.canWrite (s.readReg64 .x22 + 16#64) 8 = true)
    (published : Loaded base (publishedMemory s)) :
    ∃ finish, LocalPath base 6 (Schedule.publish base (s.readReg64 .x22)) s finish ∧ finish.pc = base + 452#64 ∧
      finish.mem = publishedMemory s ∧ finish.readReg64 .x0 = 0 ∧ finish.sp = s.sp ∧ finish.status = s.status := by
  let a := assign s .x9 (s.readReg64 .x24 - s.readReg64 .x22)
  let b := assign a .x9 (framedLengthWord s)
  let c := assign b .x10 24#64
  let d := writeHeader c
  let e := assign d .x0 0
  let finish := e.setPC (base + 452#64)
  have pcA : a.pc = base + 428#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have pcB : b.pc = base + 432#64 := by rw [assignPC, pcA, BitVec.add_assoc]; rfl
  have pcC : c.pc = base + 436#64 := by rw [assignPC, pcB, BitVec.add_assoc]; rfl
  have pcD : d.pc = base + 440#64 := by simp [d, writeHeader, State.setMem, State.advancePC, pcC, BitVec.add_assoc]
  have pcE : e.pc = base + 444#64 := by rw [assignPC, pcD, BitVec.add_assoc]; rfl
  have header : c.readReg64 .x22 = s.readReg64 .x22 := by
    simp [c, b, a, assign, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have memory : d.mem = publishedMemory s := by
    simp [d, writeHeader, publishedMemory, c, b, a, assign, State.readReg64, State.writeReg64,
      State.setMem, State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc]
  have first := LocalPath.one ⟨106, by decide⟩ pc (by decide +kernel) image running
    (show (program base).evalInst (.addSubShift .W64 .SUB .x9 .x24 .x22 .LSL 0) s = a by
      simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
        State.writeReg, assign, subtract_word, a])
  have second := LocalPath.one ⟨107, by decide⟩ pcA (by decide +kernel) image running
    (show (program base).evalInst (.addSubImm .W64 .SUB .x9 .x9 24 false) a = b by
      have sub (value : Addr) : (AddWithCarry64 value 18446744073709551591#64 true).fst = value - 24#64 :=
        subtract_word value 24#64
      simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg, assign,
        sub, a, b, framedLengthWord, State.readReg64, State.writeReg64,
        State.advancePC, RegFile.read, RegFile.write])
  have third := LocalPath.one ⟨108, by decide⟩ pcB (by decide +kernel) image running
    (evalMoveZero base b .x10 24 0)
  have cLo : c.mem.canWrite (c.readReg64 .x22 + 8#64) 8 = true := by rw [header]; exact lo
  have cHi : c.mem.canWrite (c.readReg64 .x22 + 16#64) 8 = true := by rw [header]; exact hi
  have fourth := LocalPath.one ⟨109, by decide⟩ pcC (by decide +kernel) image running (evalHeader base c cLo cHi)
  have fifth := LocalPath.one ⟨110, by decide⟩ pcD (by decide +kernel) (memory ▸ published) running
    (evalMoveZero base d .x0 0 0)
  have sixth := LocalPath.one ⟨111, by decide⟩ pcE (by decide +kernel) (memory ▸ published) running
    (show (program base).evalInst (.b 8#64) e = finish by
      simp [Program.evalInst, execInstWithSvc, finish, pcE, BitVec.add_assoc])
  have path := ((((first.append second).append third).append fourth).append fifth).append sixth
  refine ⟨finish, ?_, rfl, memory, ?_, rfl, rfl⟩
  · simpa [Schedule.publish, Schedule.control, Schedule.fetch, Schedule.write, instructionAccess,
      Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, header, BitVec.add_assoc,
      show (RegWidth.W64 == RegWidth.W32) = false from rfl, pc, pcA, pcB, pcC, pcD, pcE] using path
  · simp [finish, e, assign, State.setPC, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

theorem replay_publish {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 424#64)
    (lo : s.mem.canWrite (s.readReg64 .x22 + 8#64) 8 = true)
    (hi : s.mem.canWrite (s.readReg64 .x22 + 16#64) 8 = true)
    (published : Loaded base (publishedMemory s)) :
    ∃ finish trace, LocalPath base 6 trace s finish ∧ finish.pc = base + 452#64 ∧
      finish.mem = publishedMemory s ∧ finish.readReg64 .x0 = 0 ∧ finish.sp = s.sp ∧ finish.status = s.status := by
  obtain ⟨finish, path, stop, mem, status, sp, live⟩ := replay_publish_observed image running pc lo hi published
  exact ⟨finish, _, path, stop, mem, status, sp, live⟩

end Snappy.FrameCompress.ARM64
