import SnappyProofs.FrameUncompress.ARM64Initial
import SnappyProofs.FrameUncompress.ARM64Finish
import SnappyProofs.FrameUncompress.ARM64LiveMemory

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 25000
set_option maxHeartbeats 7000000

theorem enteredMemoryFrame {origin : Invocation} (entry : Entry origin) :
    MemoryFrame origin (prologue origin.cpu).mem := by
  refine ⟨?_, frameKeepsPermissions origin, fun _ _ read => frameKeepsRead read⟩
  intro a outside
  exact frameKeepsCells entry (fun inside => outside ⟨frameRegion origin, by simp [mutableRegions], inside⟩)

theorem prologueReady {origin : Invocation} (entry : Entry origin) :
    FrameReady origin (prologue origin.cpu) := by
  have code := (MemoryFrame.codes entry (enteredMemoryFrame entry)).wrapper
  have stored := prologueSaved origin.cpu
  have frame : (prologue origin.cpu).sp = (frameRegion origin).base := by
    change origin.cpu.sp - 144#64 = origin.stack - 144#64
    rw [entry.initialSP]
  have aligned : (prologue origin.cpu).spAligned = true := by
    change (((prologue origin.cpu).sp &&& 15#64) == 0#64) = true
    rw [frame]
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, initialFrameNat entry]
    change (origin.stack.toNat - 144) &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    have := entry.spAligned
    have := entry.spRoom
    omega
  refine ⟨code, entry.running, stored, rfl, aligned, ?_, rfl⟩
  intro i within
  rw [frame]
  have contains := frameWindow entry (offset := i) (n := 8) (by omega) (by decide)
  exact frameKeepsRead (entry.read _ (by simp) _ _ (by decide) contains)

def captured (origin : Invocation) : State := captureArguments (prologue origin.cpu)

def afterCapacity (origin : Invocation) : State := capacityResult origin.code (captured origin)

private theorem checkPreserves {base : Addr} {check : State} (origin : Invocation)
    (before : FrameReady origin check) : FrameReady origin (capacityResult base check) := by
  by_cases short : (check.readReg64 .x9).toNat < 24
  · rw [capacityResult, ite_eq_left short]
    exact ⟨before.image, before.running, before.saved, before.frame, before.aligned, before.readable, before.vectors⟩
  · rw [capacityResult, ite_eq_right short]
    exact ⟨before.image, before.running, before.saved, before.frame, before.aligned, before.readable, before.vectors⟩

theorem capacityReady {s : Invocation} (entry : Entry s) : FrameReady s (afterCapacity s) := by
  have frame := prologueReady entry
  exact checkPreserves s
    ⟨frame.image, frame.running, frame.saved, frame.frame, frame.aligned, frame.readable, frame.vectors⟩

theorem capacityMemory (s : Invocation) : (afterCapacity s).mem = (prologue s.cpu).mem := by
  unfold afterCapacity capacityResult
  split <;> rfl

theorem enteredCapacityPath {s : Invocation} (entry : Entry s) :
    ∃ count trace, ActualPath s count trace s.cpu (afterCapacity s) ∧ count ≤ 18 ∧
      (∀ earlier, Owned s earlier trace) ∧ trace = capacityEntryTrace s ∧
      (afterCapacity s).pc = s.code + if s.capacity < 24 + s.length then 496#64 else 72#64 := enterCapacity entry

end Snappy.FrameUncompress.ARM64
