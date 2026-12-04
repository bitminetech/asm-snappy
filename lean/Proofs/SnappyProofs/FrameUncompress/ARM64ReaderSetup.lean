import SnappyProofs.FrameUncompress.ARM64LoopEntry
import SnappyProofs.ReadLength.ARM64Contract

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (savePair store_pair)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

def localSpan (s : State) : State :=
  (s.setMem (savePair .x12 .x14 (s.sp + 96#64) s)).advancePC

def readerInputArg (s : State) : State :=
  (s.writeReg64 .x0 (s.sp + 96#64)).advancePC

def readerResultArg (s : State) : State :=
  (s.writeReg64 .x1 (s.sp + 112#64)).advancePC

def readerArguments (s : State) : State := readerResultArg (readerInputArg (localSpan s))

def readerState (base : Addr) (s : State) : State :=
  ((readerArguments s).writeReg64 .lr (base + 300#64)).setPC (readerBase base)

def readerEntryRows (s : State) : List Row :=
  let a := localSpan s
  let b := readerInputArg a
  let c := readerResultArg b
  [(⟨71, by decide⟩, s), (⟨72, by decide⟩, a), (⟨73, by decide⟩, b), (⟨74, by decide⟩, c)]

theorem enterReader {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 284#64) (aligned : s.spAligned = true)
    (writable : StackWritable s.mem s.sp) (apart : StackCodeSeparate base s.sp) :
    WrapperSteps base (readerEntryRows s) s (readerState base s) ∧ Loaded base (readerState base s).mem := by
  let a := localSpan s
  let b := readerInputArg a
  let c := readerResultArg b
  have pcA : a.pc = base + 288#64 := by simp [a, localSpan, State.setMem, State.advancePC, pc, BitVec.add_assoc]
  have pcB : b.pc = base + 292#64 := by simp [b, readerInputArg, State.writeReg64, State.advancePC, pcA, BitVec.add_assoc]
  have pcC : c.pc = base + 296#64 := by simp [c, readerResultArg, State.writeReg64, State.advancePC, pcB, BitVec.add_assoc]
  have high : s.mem.canWrite (s.sp + 96#64 + 8#64) 8 = true := by
    rw [BitVec.add_assoc, show 96#64 + 8#64 = 104#64 by rfl]
    exact writable 104 (by decide)
  have first := WrapperSteps.one (s := s) ⟨71, by decide⟩ pc (by decide +kernel) image running
    (store_pair (program base) s .x12 .x14 96 aligned (writable 96 (by decide)) high)
  have afterSpan : Loaded base a.mem := loadedAfterPair image apart 96 (by decide) .x12 .x14
  have second := WrapperSteps.one (s := a) ⟨72, by decide⟩ pcA (by decide +kernel) afterSpan running
    (addImmediate base a .x0 .sp 96)
  have third := WrapperSteps.one (s := b) ⟨73, by decide⟩ pcB (by decide +kernel) afterSpan running
    (addImmediate base b .x1 .sp 112)
  have linked : Step (program base) c (readerState base s) := callReader afterSpan running pcC
  have fourth : WrapperSteps base [(⟨74, by decide⟩, c)] c (readerState base s) :=
    .step ⟨74, by decide⟩ pcC afterSpan linked (.done _)
  exact ⟨first.append (second.append (third.append fourth)), afterSpan⟩

private theorem localSpanMem (s : State) :
    (localSpan s).mem = (s.mem.write64 (s.sp + 96#64) (s.readReg64 .x12)).write64
      (s.sp + 104#64) (s.readReg64 .x14) := by
  have highAddr : s.sp + 96#64 + 8#64 = s.sp + 104#64 := by rw [BitVec.add_assoc]; rfl
  simp only [localSpan, State.setMem, State.advancePC, savePair]
  exact congrArg (fun a : Addr => (s.mem.write64 (s.sp + 96#64) (s.readReg64 .x12)).write64 a
    (s.readReg64 .x14)) highAddr

theorem readerArgumentsWords (base : Addr) (s : State) :
    (readerState base s).readReg64 .x0 = s.sp + 96#64 ∧
      (readerState base s).readReg64 .x1 = s.sp + 112#64 ∧
      (readerState base s).readReg64 .lr = base + 300#64 ∧
      (readerState base s).mem.read64 (s.sp + 96#64) = s.readReg64 .x12 ∧
      (readerState base s).mem.read64 (s.sp + 104#64) = s.readReg64 .x14 := by
  let written := s.mem.write64 (s.sp + 96#64) (s.readReg64 .x12)
  have untouched : (written.write64 (s.sp + 104#64) (s.readReg64 .x14)).read64 (s.sp + 96#64) =
      written.read64 (s.sp + 96#64) :=
    SnappyProofs.ARM64Memory.write64_read64_slot written s.sp (s.readReg64 .x14)
      96 104 (by decide) (by decide) (by decide) (by decide)
  have low : (localSpan s).mem.read64 (s.sp + 96#64) = s.readReg64 .x12 := by
    rw [localSpanMem, untouched]
    exact SnappyProofs.ARM64Memory.write64_read64_same _ _ _
  have high : (localSpan s).mem.read64 (s.sp + 104#64) = s.readReg64 .x14 := by
    rw [localSpanMem]
    exact SnappyProofs.ARM64Memory.write64_read64_same _ _ _
  have sameMemory : (readerState base s).mem = (localSpan s).mem := rfl
  refine ⟨?_, ?_, ?_, sameMemory.symm ▸ low, sameMemory.symm ▸ high⟩ <;>
    simp [readerState, readerArguments, readerResultArg, readerInputArg, localSpan, State.setPC,
      State.readReg64, State.writeReg64, State.setMem, State.advancePC, RegFile.read, RegFile.write]

def readerStatusTest (base : Addr) (s : State) : State :=
  s.setPC (base + if s.readReg64 .x0 = 0#64 then 304#64 else 488#64)

theorem handleReaderStatus {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 300#64) :
    WrapperSteps base [(⟨75, by decide⟩, s)] s (readerStatusTest base s) := by
  have action : (program base).evalInst (.cbz .W64 true .x0 188) s = readerStatusTest base s := by
    by_cases ok : s.readReg64 .x0 = 0#64 <;>
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.advancePC, State.setPC,
        readerStatusTest, ok, pc, BitVec.add_assoc]
  exact WrapperSteps.one ⟨75, by decide⟩ pc (by decide +kernel) image running action

end Snappy.FrameUncompress.ARM64
