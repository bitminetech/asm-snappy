import SnappyProofs.FrameCompress.RISCV64OutputGate
import SnappyProofs.FrameCompress.RISCV64SavedFrame

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

namespace Snappy.FrameCompress.RISCV64
open Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region containsOffset separatedPoint)
open SnappyProofs.ARM64Memory

theorem stackAt_add (p : Placement) (off i : Nat) :
    p.stackAt off + BitVec.ofNat 64 i = p.stackAt (off + i) := by
  simp [Placement.stackAt, BitVec.ofNat_add, BitVec.add_assoc]

theorem frameOutside {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (n : Nat)
    (count : n ≤ 9) (a : Addr) (outside : ¬start.place.fullStack.contains a 1) :
    (frameMemory start n).cells a = start.memory.cells a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [frameMemory_next]
    have original := ih (by omega)
    rw [← original]
    apply write64_cells_outside
    intro i small same
    rw [same, stackAt_add] at outside
    exact outside (stackWithin entry (by omega : 8 * n + i + 1 ≤ 112) (by decide))

theorem scratchStackSeparate {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    start.place.scratch.disjoint start.place.fullStack := by
  have pairs := entry.separate
  change [start.place.wrapperPC, start.place.crcPC, start.place.rawPC raw,
    start.place.input, start.place.output, start.place.scratch, start.place.fullStack, start.place.crcTable].Pairwise
    Region.disjoint at pairs
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at pairs
  exact pairs.2.2.2.2.2.1 start.place.fullStack (Or.inl rfl)

theorem loadScratchValue {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    (frameMemory start 9).read64 start.place.scratch.base = BitVec.ofNat 64 start.place.scratchCapacity := by
  have original : start.memory.read64 start.place.scratch.base =
      BitVec.ofNat 64 start.place.scratchCapacity := by
    rw [← entry.scratchHeader, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← original]
  apply read64_eq_of_cells
  intro i small
  apply frameOutside entry 9 (by decide)
  have within := containsOffset (entry.valid start.place.scratch (by simp))
    (by have minimum := entry.scratchGeometric.1; omega : i + 1 ≤ start.place.scratch.size) (by decide)
  intro stack
  exact separatedPoint (scratchStackSeparate entry) within stack

theorem outputStackSeparate {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    start.place.output.disjoint start.place.fullStack := by
  have pairs := entry.separate
  change [start.place.wrapperPC, start.place.crcPC, start.place.rawPC raw,
    start.place.input, start.place.output, start.place.scratch, start.place.fullStack, start.place.crcTable].Pairwise
    Region.disjoint at pairs
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at pairs
  exact pairs.2.2.2.2.1 start.place.fullStack (Or.inr (Or.inl rfl))

theorem loadOutputValue {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    (frameMemory start 9).read64 start.place.output.base = BitVec.ofNat 64 start.place.outputCapacity := by
  have original : start.memory.read64 start.place.output.base =
      BitVec.ofNat 64 start.place.outputCapacity := by
    rw [← entry.outputHeader, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← original]
  apply read64_eq_of_cells
  intro i small
  apply frameOutside entry 9 (by decide)
  have within := containsOffset (entry.valid start.place.output (by simp))
    (by have minimum := entry.outputGeometric.1; omega : i + 1 ≤ start.place.output.size) (by decide)
  intro stack
  exact separatedPoint (outputStackSeparate entry) within stack

end Snappy.FrameCompress.RISCV64
