import SnappyProofs.FrameUncompress.RISCV64PayloadView

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Region separatedPoint containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containedAt containsSubregion)
open Snappy.UncompressBlock.RISCV64 (ByteView)

theorem stackStoreKeepsOutput {start : Invocation} (entry : Entry start) (memory : Memory)
    (slot : Fin 16) (value : Addr) {address : Addr} (owned : start.place.outputBytes.contains address 1) :
    (memory.write64 (stackSlot start.place slot) value).cells address = memory.cells address := by
  have frame : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
  have apart := (List.pairwise_cons.mp entry.mutableSeparate).1 start.place.outputBytes (by simp)
  have low := slot.isLt
  have allocated := stackContained entry (offset := 8 * slot.val) (length := 8) (by omega)
  apply storeOutside (entryMutable entry frame) allocated
  exact fun alias => separatedPoint apart alias owned

theorem stackStoreSlice {start : Invocation} (entry : Entry start) (memory : Memory)
    (slot : Fin 16) (word : Addr) (base : Addr) (bytes : ByteArray)
    (owned : start.place.outputBytes.contains base bytes.size) (view : ByteView memory base bytes) :
    ByteView (memory.write64 (stackSlot start.place slot) word) base bytes := by
  intro i small
  have r := entryMutable entry (region := start.place.outputBytes) (by simp [Placement.mutable])
  have lane := (containedAt r owned small).2
  unfold Arm64.Memory.read8
  rw [stackStoreKeepsOutput entry memory slot word lane]
  exact view i small

theorem stackStoreCapacity {start : Invocation} (entry : Entry start) (memory : Memory)
    (slot : Fin 16) (word : Addr) :
    (memory.write64 (stackSlot start.place slot) word).read64 start.place.output = memory.read64 start.place.output := by
  have bounds : start.place.outputBytes.contains start.place.output 8 := by
    have full := outputContained entry (offset := 0) (length := 8) (by change _ ≤ max 8 start.place.capacity; omega)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using full
  apply read64_eq_of_cells
  intro i small
  have r := entryMutable entry (region := start.place.outputBytes) (by simp [Placement.mutable])
  exact stackStoreKeepsOutput entry memory slot word (containedAt r bounds small).2

end Snappy.FrameUncompress.RISCV64
