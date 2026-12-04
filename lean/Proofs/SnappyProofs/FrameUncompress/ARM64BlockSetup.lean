import SnappyProofs.FrameUncompress.ARM64DataGuards

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (pullPair restore_pair savePair store_pair)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def pullBlockInput (s : State) : State := pullPair .x2 .x3 96 s
def skipBlockPreamble (s : State) : State :=
  (s.writeReg64 .x2 (s.readReg64 .x2 + s.readReg64 .x5)).advancePC
def shrinkBlockInput (s : State) : State :=
  (s.writeReg64 .x3 (s.readReg64 .x3 - s.readReg64 .x5)).advancePC
def saveBlockInput (s : State) : State :=
  (s.setMem (savePair .x2 .x3 (s.sp + 96#64) s)).advancePC
def setBlockOutput (s : State) : State :=
  (s.writeReg64 .x9 (s.readReg64 .x27 + s.readReg64 .x25)).advancePC
def saveBlockOutput (s : State) : State :=
  (s.setMem (savePair .x9 .x4 (s.sp + 112#64) s)).advancePC
def setBlockInputArg (s : State) : State := (s.writeReg64 .x0 (s.sp + 96#64)).advancePC
def setBlockOutputArg (s : State) : State := (s.writeReg64 .x1 (s.sp + 112#64)).advancePC

def blockDescriptorState (s : State) : State :=
  saveBlockOutput (setBlockOutput (saveBlockInput (shrinkBlockInput (skipBlockPreamble (pullBlockInput s)))))

def blockState (base : Addr) (s : State) : State :=
  let ready := setBlockOutputArg (setBlockInputArg (blockDescriptorState s))
  (ready.writeReg64 .lr (base + 364#64)).setPC (blockBase base)

def blockSetupRows (s : State) : List Row :=
  let a := pullBlockInput s
  let b := skipBlockPreamble a
  let c := shrinkBlockInput b
  let d := saveBlockInput c
  let e := setBlockOutput d
  let f := saveBlockOutput e
  let g := setBlockInputArg f
  let h := setBlockOutputArg g
  [(⟨82, by decide⟩, s), (⟨83, by decide⟩, a), (⟨84, by decide⟩, b),
    (⟨85, by decide⟩, c), (⟨86, by decide⟩, d), (⟨87, by decide⟩, e),
    (⟨88, by decide⟩, f), (⟨89, by decide⟩, g), (⟨90, by decide⟩, h)]

theorem prepareCompressedBlock {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 328#64) (aligned : s.spAligned = true)
    (inputStart : s.mem.canRead (s.sp + 96#64) 8 = true)
    (inputCount : s.mem.canRead (s.sp + 104#64) 8 = true)
    (writable : StackWritable s.mem s.sp) (apart : StackCodeSeparate base s.sp) :
    WrapperSteps base (blockSetupRows s) s (blockState base s) ∧ Loaded base (blockState base s).mem := by
  let a := pullBlockInput s
  let b := skipBlockPreamble a
  let c := shrinkBlockInput b
  let d := saveBlockInput c
  let e := setBlockOutput d
  let f := saveBlockOutput e
  let g := setBlockInputArg f
  let h := setBlockOutputArg g
  have pcA : a.pc = base + 332#64 := by
    simp [a, pullBlockInput, pullPair, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have pcB : b.pc = base + 336#64 := by
    simp [b, skipBlockPreamble, State.advancePC, State.writeReg64, pcA, BitVec.add_assoc]
  have pcC : c.pc = base + 340#64 := by
    simp [c, shrinkBlockInput, State.advancePC, State.writeReg64, pcB, BitVec.add_assoc]
  have pcD : d.pc = base + 344#64 := by
    simp [d, saveBlockInput, State.advancePC, State.setMem, pcC, BitVec.add_assoc]
  have pcE : e.pc = base + 348#64 := by
    simp [e, setBlockOutput, State.advancePC, State.writeReg64, pcD, BitVec.add_assoc]
  have pcF : f.pc = base + 352#64 := by
    simp [f, saveBlockOutput, State.advancePC, State.setMem, pcE, BitVec.add_assoc]
  have pcG : g.pc = base + 356#64 := by
    simp [g, setBlockInputArg, State.advancePC, State.writeReg64, pcF, BitVec.add_assoc]
  have pcH : h.pc = base + 360#64 := by
    simp [h, setBlockOutputArg, State.advancePC, State.writeReg64, pcG, BitVec.add_assoc]
  have high : s.mem.canRead (s.sp + 96#64 + 8#64) 8 = true := by
    rw [BitVec.add_assoc, show 96#64 + 8#64 = 104#64 from rfl]
    exact inputCount
  have first := WrapperSteps.one (s := s) (final := a) ⟨82, by decide⟩ pc (by decide +kernel) image running
    (restore_pair (program base) s .x2 .x3 96 aligned inputStart high)
  have second := WrapperSteps.one (s := a) (final := b) ⟨83, by decide⟩ pcA (by decide +kernel) image running
    (addRegister base a .x2 .x2 .x5)
  have third := WrapperSteps.one (s := b) (final := c) ⟨84, by decide⟩ pcB (by decide +kernel) image running
    (subtractRegister base b .x3 .x3 .x5)
  have highWrite : c.mem.canWrite (c.sp + 96#64 + 8#64) 8 = true := by
    rw [BitVec.add_assoc, show 96#64 + 8#64 = 104#64 from rfl]
    exact writable 104 (by decide)
  have fourth := WrapperSteps.one (s := c) (final := d) ⟨85, by decide⟩ pcC (by decide +kernel) image running
    (store_pair (program base) c .x2 .x3 96 aligned (writable 96 (by decide)) highWrite)
  have imageD : Loaded base d.mem := loadedAfterPair (s := c) image apart 96 (by decide) .x2 .x3
  have fifth := WrapperSteps.one (s := d) (final := e) ⟨86, by decide⟩ pcD (by decide +kernel) imageD running
    (addRegister base d .x9 .x27 .x25)
  have outputWritable : StackWritable e.mem e.sp := by
    have memory : e.mem = savePair .x2 .x3 (s.sp + 96#64) c := rfl
    intro offset inside
    rw [memory]
    simp only [savePair, SnappyProofs.ARM64Memory.write64_canWrite]
    exact writable offset inside
  have highOutput : e.mem.canWrite (e.sp + 112#64 + 8#64) 8 = true := by
    rw [BitVec.add_assoc, show 112#64 + 8#64 = 120#64 from rfl]
    exact outputWritable 120 (by decide)
  have sixth := WrapperSteps.one (s := e) (final := f) ⟨87, by decide⟩ pcE (by decide +kernel) imageD running
    (store_pair (program base) e .x9 .x4 112 aligned (outputWritable 112 (by decide)) highOutput)
  have imageF : Loaded base f.mem := loadedAfterPair (s := e) imageD apart 112 (by decide) .x9 .x4
  have seventh := WrapperSteps.one (s := f) (final := g) ⟨88, by decide⟩ pcF (by decide +kernel) imageF running
    (addImmediate base f .x0 .sp 96)
  have eighth := WrapperSteps.one (s := g) (final := h) ⟨89, by decide⟩ pcG (by decide +kernel) imageF running
    (addImmediate base g .x1 .sp 112)
  have ninth : WrapperSteps base [(⟨90, by decide⟩, h)] h (blockState base s) :=
    .step ⟨90, by decide⟩ pcH imageF (callBlock imageF running pcH) (.done _)
  exact ⟨first.append (second.append (third.append (fourth.append (fifth.append (sixth.append
    (seventh.append (eighth.append ninth))))))), imageF⟩

def blockStatusTest (base : Addr) (s : State) : State :=
  s.setPC (base + if s.readReg64 .x0 = 0#64 then 368#64 else 488#64)

theorem handleBlockStatus {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 364#64) :
    WrapperSteps base [(⟨91, by decide⟩, s)] s (blockStatusTest base s) := by
  have action : (program base).evalInst (.cbz .W64 true .x0 124) s = blockStatusTest base s := by
    by_cases ok : s.readReg64 .x0 = 0#64 <;>
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.advancePC, State.setPC,
        blockStatusTest, ok, pc, BitVec.add_assoc]
  exact WrapperSteps.one ⟨91, by decide⟩ pc (by decide +kernel) image running action

end Snappy.FrameUncompress.ARM64
