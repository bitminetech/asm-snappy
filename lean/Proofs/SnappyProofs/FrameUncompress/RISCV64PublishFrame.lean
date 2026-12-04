import SnappyProofs.FrameUncompress.RISCV64Publish
import SnappyProofs.FrameUncompress.RISCV64Scope
import SnappyProofs.FrameUncompress.RISCV64Saved

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Region containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (containedAt)

theorem storeOutside {r : Region} {memory : Memory} {dest word : Addr} (valid : r.valid)
    (wide : r.contains dest 8) (address : Addr) (apart : ¬r.contains address 1) :
    (memory.write64 dest word).cells address = memory.cells address := by
  apply write64_cells_outside
  intro i small eq
  exact apart (eq.symm ▸ (containedAt valid wide small).2)

theorem publishFrame {start : Invocation} (entry : Entry start) (memory : Memory) {used wanted : Addr}
    (enough : 24 ≤ start.place.capacity) (saved : FrameSaved start memory) :
    FrameSaved start (publishMemory start.place memory used wanted) := by
  have frame := entryMutable entry (region := start.place.frame) (by simp [Placement.mutable])
  have output := entryMutable entry (region := start.place.outputBytes) (by simp [Placement.mutable])
  have consumed := entryMutable entry (region := start.place.consumedWord) (by simp [Placement.mutable])
  have sep := (List.pairwise_cons.mp entry.mutableSeparate).1
  have sepOutput := sep start.place.outputBytes (by simp)
  have sepConsumed := sep start.place.consumedWord (by simp)
  have report : start.place.consumedWord.contains start.place.consumed 8 := by
    have span := containsOffset consumed (offset := 0) (width := 8) (by change 8 ≤ 8; decide) (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Placement.consumedWord] using span
  intro i small
  refine (read64_eq_of_cells _ _ _ ?_).trans (saved i small)
  intro j lane
  have savedSlot := stackContained entry (offset := 8 * i) (length := 8) (by omega)
  have savedLane := (containedAt frame savedSlot lane).2
  have outside (addr : Addr) (inside : start.place.frame.contains addr 1) :
      ¬start.place.outputBytes.contains addr 1 ∧ ¬start.place.consumedWord.contains addr 1 :=
    ⟨fun hit => separatedPoint sepOutput inside hit, fun hit => separatedPoint sepConsumed inside hit⟩
  have atLane := outside _ savedLane
  have ptr := outputContained entry (offset := 8) (length := 8) (by change _ ≤ max 8 start.place.capacity; omega)
  have len := outputContained entry (offset := 16) (length := 8) (by change _ ≤ max 8 start.place.capacity; omega)
  unfold publishMemory
  exact (storeOutside output len _ atLane.1).trans
    ((storeOutside output ptr _ atLane.1).trans (storeOutside consumed report _ atLane.2))

end Snappy.FrameUncompress.RISCV64
