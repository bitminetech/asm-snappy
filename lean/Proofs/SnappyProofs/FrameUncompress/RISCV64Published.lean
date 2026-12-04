import SnappyProofs.FrameUncompress.RISCV64PublishFrame
import SnappyProofs.FrameUncompress.RISCV64LoopInvariant
import SnappyProofs.FrameUncompress.RISCV64ReturnStatus

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Event Region containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (containedAt byteOffsetNat)
open Snappy.UncompressBlock.RISCV64 (ByteView)

structure Published (start : Invocation) (m : Memory) (used : Nat) (payload : ByteArray) : Prop where
  length : payload.size = start.place.length
  outputRoom : 24 + payload.size ≤ start.place.outputBytes.size
  capacity : m.read64 start.place.output = start.memory.read64 start.place.output
  consumed : m.read64 start.place.consumed = BitVec.ofNat 64 used
  dataWord : m.read64 (start.place.output + 8#64) = 24#64
  sizeWord : m.read64 (start.place.output + 16#64) = BitVec.ofNat 64 start.place.length
  output : ByteView m (start.place.output + 24#64) payload

private theorem separateOutputConsumed {start : Invocation} (entry : Entry start) :
    start.place.outputBytes.disjoint start.place.consumedWord := by
  have h := entry.mutableSeparate
  unfold Placement.mutable at h
  exact (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).1 _ (by simp)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
theorem finalPublish {start : Invocation} (entry : Entry start) (memory : Memory) (used : Nat) (payload : ByteArray)
    (size : payload.size = start.place.length) (enough : 24 + start.place.length ≤ start.place.capacity)
    (capacity : memory.read64 start.place.output = start.memory.read64 start.place.output)
    (bytes : ByteView memory (start.place.output + 24#64) payload) :
    Published start (publishMemory start.place memory (BitVec.ofNat 64 used) (BitVec.ofNat 64 start.place.length))
      used payload := by
  let p := start.place
  let report := memory.write64 p.consumed (BitVec.ofNat 64 used)
  let pointer := report.write64 (p.output + 8#64) 24#64
  let output := pointer.write64 (p.output + 16#64) (BitVec.ofNat 64 p.length)
  have valid := entryMutable entry (region := p.outputBytes) (by simp [p, Placement.mutable])
  have reportValid := entryMutable entry (region := p.consumedWord) (by simp [p, Placement.mutable])
  have ptrSlot := outputContained entry (offset := 8) (length := 8) (by change _ ≤ max 8 start.place.capacity; omega)
  have nSlot := outputContained entry (offset := 16) (length := 8) (by change _ ≤ max 8 start.place.capacity; omega)
  have capSlot : p.outputBytes.contains p.output 8 := by
    have room := outputContained entry (offset := 0) (length := 8) (by change _ ≤ max 8 start.place.capacity; omega)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using room
  have reportSlot : p.consumedWord.contains p.consumed 8 := by
    have room := containsOffset reportValid (offset := 0) (width := 8) (by change 8 ≤ 8; decide) (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Placement.consumedWord] using room
  have outApart := separateOutputConsumed entry
  have reportOutside (addr : Addr) (within : p.outputBytes.contains addr 1) :
      report.cells addr = memory.cells addr :=
    storeOutside reportValid reportSlot addr (fun hit => separatedPoint outApart within hit)
  have reportPreserved : output.read64 p.consumed = report.read64 p.consumed := by
    apply read64_eq_of_cells
    intro i small
    have within := (containedAt reportValid reportSlot small).2
    have apart : ¬p.outputBytes.contains (p.consumed + BitVec.ofNat 64 i) 1 :=
      fun hit => separatedPoint outApart hit within
    exact (storeOutside valid nSlot _ apart).trans (storeOutside valid ptrSlot _ apart)
  have capFirst : report.read64 p.output = memory.read64 p.output := by
    exact read64_eq_of_cells _ _ _ (fun i small => reportOutside _ (containedAt valid capSlot small).2)
  refine ⟨size, ?_, ?_, reportPreserved.trans (write64_read64_same _ _ _), ?_, write64_read64_same _ _ _, ?_⟩
  · change 24 + payload.size ≤ max 8 start.place.capacity
    omega
  · change output.read64 p.output = _
    have h16 := write64_read64_slot pointer p.output (BitVec.ofNat 64 p.length) 0 16
      (by decide) (by decide) (by decide) (by decide)
    rw [ite_eq_right (by decide : (0 : Nat) ≠ 16)] at h16
    have h8 := write64_read64_slot report p.output 24#64 0 8
      (by decide) (by decide) (by decide) (by decide)
    rw [ite_eq_right (by decide : (0 : Nat) ≠ 8)] at h8
    have zero : (p.output + BitVec.ofNat 64 0) = p.output := BitVec.add_zero _
    rw [zero] at h16 h8
    exact h16.trans (h8.trans (capFirst.trans capacity))
  · change output.read64 (p.output + BitVec.ofNat 64 8) = _
    have h := write64_read64_slot pointer p.output (BitVec.ofNat 64 p.length) 8 16
      (by decide) (by decide) (by decide) (by decide)
    rw [ite_eq_right (by decide : (8 : Nat) ≠ 16)] at h
    exact h.trans (write64_read64_same _ _ _)
  · intro i small
    let a := p.output + 24#64 + BitVec.ofNat 64 i
    have n : 24 + i < p.outputBytes.size := by
      change _ < max 8 start.place.capacity
      omega
    have address : a = p.output + BitVec.ofNat 64 (24 + i) := by
      unfold a
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have aNat : a.toNat = p.output.toNat + (24 + i) := by rw [address]; exact byteOffsetNat valid n
    have ptrNat : (p.output + 8#64).toNat = p.output.toNat + 8 :=
      byteOffsetNat valid (offset := 8) (by change _ < max 8 start.place.capacity; omega)
    have nNat : (p.output + 16#64).toNat = p.output.toNat + 16 :=
      byteOffsetNat valid (offset := 16) (by change _ < max 8 start.place.capacity; omega)
    have outLane : p.outputBytes.contains a 1 := by
      rw [address]
      exact outputContained entry (offset := 24 + i) (length := 1) (by exact n)
    have none (slot : Nat) (destination : Addr) (destNat : destination.toNat = p.output.toNat + slot)
        (earlier : slot + 8 ≤ 24) : ∀ j < 8, a ≠ destination + BitVec.ofNat 64 j := by
      intro j small eq
      have h := congrArg BitVec.toNat eq
      have x := entry.outputEnd
      change p.output.toNat + p.outputBytes.size < 2^64 at x
      rw [aNat, BitVec.toNat_add, BitVec.toNat_ofNat, destNat,
        Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega : p.output.toNat + slot + j < 2^64)] at h
      omega
    have immutable : output.cells a = memory.cells a := by
      refine (write64_cells_outside _ _ _ _ (none 16 _ nNat (by decide))).trans ?_
      exact (write64_cells_outside _ _ _ _ (none 8 _ ptrNat (by decide))).trans (reportOutside a outLane)
    change output.read8 a = _
    unfold Arm64.Memory.read8
    rw [immutable]
    exact bytes i small

end Snappy.FrameUncompress.RISCV64
