import SnappyProofs.FrameCompress.RISCV64SuccessfulLoop
import SnappyProofs.FrameCompress.RISCV64Publish

noncomputable section

set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event Region separatedPoint containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containsSubregion)
open EthLib.Networking.Snappy

theorem identifier_copy (p : Placement) (m : Memory) :
    identifierMem p m = copyMem m p.outputPayload.base streamIdentifier := by
  rw [identifierMem, writeByteList_store_eight]
  have addr (a : Addr) (n : Nat) : BitVec.ofNat 64 (a.toNat + n) = a + BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp [-BitVec.toNat_add, Placement.outputPayload, streamIdentifier, copyMem, storeBytes, writeByteList, List.ofFn_succ, addr,
    Arm64.Memory.write64, BitVec.add_assoc]

theorem identifier_saved {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place)
    {memory : Memory} (saved : FrameSaved s memory) : FrameSaved s (identifierMem s.place memory) := by
  intro i valid
  rw [← saved i valid, identifier_copy]
  apply read64_eq_of_cells
  intro j lane
  apply copyMem_outside
  intro k index same
  have stack : s.place.fullStack.contains (s.place.stackAt (8 * i) + BitVec.ofNat 64 j) 1 := by
    rw [stackAt_add]
    exact stackWithin entry (by omega) (by decide)
  have size : streamIdentifier.length = 10 := rfl
  have bound := space.2
  unfold requiredCapacity SnappyReference.frameBound at bound
  have dst := containsOffset (output_valid entry space) (offset := k) (width := 1)
    (by change k + 1 ≤ s.place.outputCapacity - 24; omega) (by decide)
  have actual := containsSubregion (outputPayloadIn entry space) dst
  exact separatedPoint (outputStackSeparate entry) actual (same ▸ stack)

theorem headerByteDistinction {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place)
    {i j : Nat} (payload : i < s.place.outputCapacity - 24) (head : j < 24) :
    s.place.outputPayload.base + BitVec.ofNat 64 i ≠ s.place.output.base + BitVec.ofNat 64 j := by
  have cap := entry.outputGeometric.2
  have needed := space.2
  unfold requiredCapacity at needed
  have base : s.place.outputPayload.base.toNat = s.place.output.base.toNat + 24 := by
    exact byteOffsetNat (entry.valid s.place.output (by simp)) (offset := 24) (by
      have min : EthLib.Networking.Snappy.streamIdentifier.length = 10 := rfl
      unfold SnappyReference.frameBound at needed
      omega)
  intro eq
  have nums := congrArg BitVec.toNat eq
  rw [byteOffsetNat (output_valid entry space) payload, base,
    byteOffsetNat (entry.valid s.place.output (by simp)) (by omega : j < s.place.output.size)] at nums
  omega

theorem outputHeaderLane {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place)
    {i : Nat} (small : i < 24) : s.place.output.contains (s.place.output.base + BitVec.ofNat 64 i) 1 := by
  have cap := entry.outputGeometric.2
  have needs := space.2
  unfold requiredCapacity at needs
  exact containsOffset (entry.valid s.place.output (by simp)) (by omega) (by decide)

theorem publish_saved {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place)
    {m : Memory} {length : Nat} (saved : FrameSaved s m) : FrameSaved s (publishMem s.place m length) := by
  intro i bank
  rw [← saved i bank]
  apply read64_eq_of_cells
  intro j small
  have stk : s.place.fullStack.contains (s.place.stackAt (8 * i) + BitVec.ofNat 64 j) 1 := by
    rw [stackAt_add]
    exact stackWithin entry (by omega) (by decide)
  have apart {pos : Nat} (h : pos + 8 ≤ 24) (k : Nat) (bound : k < 8) :
      s.place.stackAt (8 * i) + BitVec.ofNat 64 j ≠
        s.place.output.base + BitVec.ofNat 64 pos + BitVec.ofNat 64 k := by
    intro same
    have dst := outputHeaderLane entry space (by omega : pos + k < 24)
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at same
    exact separatedPoint (outputStackSeparate entry) dst (same ▸ stk)
  change ((m.write64 (s.place.output.base + 8#64) 24#64).write64 (s.place.output.base + 16#64)
    (BitVec.ofNat 64 length)).cells _ = _
  rw [write64_cells_outside _ _ _ _ (apart (pos := 16) (by decide)),
    write64_cells_outside _ _ _ _ (apart (pos := 8) (by decide))]

theorem publish_preserves_payload {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place)
    {m : Memory} (length : Nat) {i : Nat} (valid : i < s.place.outputCapacity - 24) :
    (publishMem s.place m length).cells (s.place.outputPayload.base + BitVec.ofNat 64 i) =
      m.cells (s.place.outputPayload.base + BitVec.ofNat 64 i) := by
  have apart {p : Nat} (within : p + 8 ≤ 24) (j : Nat) (lane : j < 8) :
      s.place.outputPayload.base + BitVec.ofNat 64 i ≠ s.place.output.base + BitVec.ofNat 64 p + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact headerByteDistinction entry space valid (by omega)
  unfold publishMem
  rw [write64_cells_outside _ _ _ _ (apart (p := 16) (by decide)),
    write64_cells_outside _ _ _ _ (apart (p := 8) (by decide))]

theorem physical_frame_bytes {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place)
    {final : Cursor s} (original : Memory) {data : List UInt8} (fits : data.length ≤ s.place.outputCapacity - 24)
    (mem : ∀ i < data.length, final.memory.cells (s.place.outputPayload.base + BitVec.ofNat 64 i) =
      (copyMem original s.place.outputPayload.base data).cells (s.place.outputPayload.base + BitVec.ofNat 64 i)) :
    RawBytes final.machine s.place.outputPayload.base data := by
  intro i b found
  have lane := (List.getElem?_eq_some_iff.mp found).1
  have limit : data.length < 2 ^ 64 := by
    have native := entry.native s.place.output (by simp)
    unfold NativeExtent at native
    have cap := entry.outputGeometric.2
    omega
  have readback : ∀ (memory : Memory) (a : Addr) (data : List UInt8) (i : Nat) (b : UInt8),
      data.length < 2 ^ 64 → data[i]? = some b →
      (copyMem memory a data).read8 (a + BitVec.ofNat 64 i) = b.toBitVec := by
    intro memory a bytes
    induction bytes generalizing memory a with
    | nil => intro i b _ none; simp at none
    | cons h t ih =>
      intro i b short found
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found
        subst b
        have apart (j : Nat) (small : j < t.length) : a ≠ a + 1#64 + BitVec.ofNat 64 j := by
          intro same
          rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at same
          have eq := (BitVec.add_right_inj a).mp ((BitVec.add_zero a).trans same)
          have nat := congrArg BitVec.toNat eq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at short; omega : 1 + j < 2 ^ 64)] at nat
          omega
        have cells := copyMem_outside (memory.write8 a h.toBitVec) (a + 1#64) a t apart
        change (copyMem (memory.write8 a h.toBitVec) (a + 1#64) t).read8 (a + 0#64) = _
        rw [BitVec.add_zero]
        unfold Arm64.Memory.read8
        rw [cells]
        change (memory.write8 a h.toBitVec).read8 a = _
        simp [readByteWrite]
      | succ i =>
        change (copyMem (memory.write8 a h.toBitVec) (a + 1#64) t).read8 (a + BitVec.ofNat 64 (i + 1)) = _
        rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i), ← BitVec.add_assoc]
        exact ih _ _ _ _ (by simp at short; omega) found
  have laneOwned := output_at entry space (offset := i) (width := 1) (by omega) (by decide)
  have writable := entry.grants.write final.machine final.memory (s.place.outputPayload.base + BitVec.ofNat 64 i)
    1 final.system final.permissions laneOwned (.inl rfl)
  have read := readback original s.place.outputPayload.base data i b limit found
  have equal : final.memory.read8 (s.place.outputPayload.base + BitVec.ofNat 64 i) = b.toBitVec := by
    unfold Arm64.Memory.read8 at read ⊢
    rw [mem i lane]
    exact read
  rw [← equal]
  apply final.ram
  have permission := writable.accessible
  unfold Arm64.Memory.canWrite at permission
  cases h : final.memory.perm (s.place.outputPayload.base + BitVec.ofNat 64 i) <;>
    simp [Arm64.Memory.allPerm, h] at permission ⊢

end Snappy.FrameCompress.RISCV64
