import SnappyProofs.FrameCompress.RISCV64SuccessMemory
import SnappyProofs.FrameCompress.RISCV64GateMemory

noncomputable section

set_option maxRecDepth 15000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Region containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containsSubregion)

private theorem physicalByte {s : Invocation} (entry : Entry rawImage s) (cur : Cursor s) (address : Addr)
    (allowed : Writable s.place address 1) : cur.machine.mem.get? address.toNat = some (cur.memory.read8 address) := by
  have permission := (entry.grants.write cur.machine cur.memory address 1 cur.system cur.permissions allowed (.inl rfl)).accessible
  have mapped : (cur.memory.perm address).isSome = true := by
    unfold Arm64.Memory.canWrite at permission
    cases h : cur.memory.perm address <;> simp [Arm64.Memory.allPerm, h] at permission ⊢
  exact cur.ram address mapped

private theorem write64ReadByte (m : Memory) (dest value : Addr) (i : Nat) (inside : i < 8) :
    (m.write64 dest value).read8 (dest + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  have possible : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64.Memory.write64, readByteWrite, BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.add_right_inj] <;> rfl

private theorem labelRange {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place)
    {i : Nat} (small : i < 16) :
    (⟨s.place.output.base + 8#64,16⟩ : Region).contains (s.place.output.base + 8#64 + BitVec.ofNat 64 i) 1 := by
  have ext := entry.native s.place.output (by simp)
  unfold NativeExtent at ext
  have allowed : (⟨s.place.output.base + 8#64,16⟩ : Region).valid := by
    have number : (s.place.output.base + 8#64).toNat = s.place.output.base.toNat + 8 :=
      byteOffsetNat (entry.valid s.place.output (by simp)) (offset := 8) (by
        have cap := space.2
        have size := entry.outputGeometric.2
        unfold requiredCapacity at cap
        omega)
    change (s.place.output.base + 8#64).toNat + 16 ≤ 2 ^ 64
    rw [number]
    omega
  exact containsOffset allowed (by change i + 1 ≤ 16; omega) (by decide)

theorem physicalHeader {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place)
    (after : Cursor s) (before : Memory) (len : Nat) (published : after.memory = publishMem s.place before len) :
    RawWord after.machine (s.place.output.base + 8) 24 ∧
      RawWord after.machine (s.place.output.base + 16) (BitVec.ofNat 64 len) := by
  have bound := space.2
  have cap := entry.outputGeometric.2
  have ext := entry.valid s.place.output (by simp)
  have add (i : Nat) (room : i < 24) : (s.place.output.base + BitVec.ofNat 64 i).toNat =
      s.place.output.base.toNat + i := byteOffsetNat ext (by unfold requiredCapacity at bound; omega)
  constructor
  · intro i inside
    change after.machine.mem.get? ((s.place.output.base + 8#64 + BitVec.ofNat 64 i).toNat) = _
    have allowed : Writable s.place (s.place.output.base + 8#64 + BitVec.ofNat 64 i) 1 :=
      .inr (.inl ⟨space, labelRange entry space (by omega)⟩)
    rw [physicalByte entry after _ allowed, published]
    unfold publishMem
    congr 1
    have apart (j : Nat) (tiny : j < 8) :
        s.place.output.base + 8#64 + BitVec.ofNat 64 i ≠ s.place.output.base + 16#64 + BitVec.ofNat 64 j := by
      intro collision
      have h := congrArg BitVec.toNat collision
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat,
        BitVec.add_assoc, BitVec.ofNat_add_ofNat, add _ (by omega), add _ (by omega)] at h
      omega
    unfold Arm64.Memory.read8
    rw [write64_cells_outside _ _ _ _ apart]
    exact write64ReadByte before _ _ i inside
  · intro i inside
    change after.machine.mem.get? ((s.place.output.base + 16#64 + BitVec.ofNat 64 i).toNat) = _
    have allowed : Writable s.place (s.place.output.base + 16#64 + BitVec.ofNat 64 i) 1 := by
      have loc := labelRange entry space (i := 8 + i) (by omega)
      have same : s.place.output.base + 8#64 + BitVec.ofNat 64 (8 + i) =
          s.place.output.base + 16#64 + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc (s.place.output.base)]
        rfl
      exact .inr (.inl ⟨space, same ▸ loc⟩)
    rw [physicalByte entry after _ allowed, published]
    exact congrArg some (write64ReadByte _ _ _ i inside)

end Snappy.FrameCompress.RISCV64
