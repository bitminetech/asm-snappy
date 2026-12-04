import SnappyProofs.CompressBlock.RISCV64InitTable
import SnappyProofs.CompressBlock.RISCV64ProbeLookup

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open SnappyProofs.ARM64Memory

private theorem offsetDifferent (base : Addr) {i j : Nat}
    (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (different : i ≠ j) :
    base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
  intro same
  apply different
  have bits := (BitVec.add_right_inj base).mp same
  have numbers := congrArg BitVec.toNat bits
  simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using numbers

private theorem byteZero (m : Memory) (addr : Addr) (i : Nat) (hi : i < 8) :
    (m.write64 addr 0#64).read8 (addr + BitVec.ofNat 64 i) = 0#8 := by
  have value : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases value with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64.Memory.read8, Arm64.Memory.write64, Arm64.Memory.write8, BitVec.add_right_inj]

/-- Clearing later rows keeps earlier initialized bytes unchanged. -/
private theorem clearOutside (start : Call) (m : Memory) (row count i : Nat)
    (earlier : i < 8 * row) (fits : row + count ≤ 4096) :
    (clearedMemory start m row count).cells (start.scratch + BitVec.ofNat 64 i) =
        m.cells (start.scratch + BitVec.ofNat 64 i) := by
  induction count generalizing m row with
  | zero => simp [clearedMemory, List.range'_zero]
  | succ count ih =>
    unfold clearedMemory
    rw [List.range'_succ, List.foldl_cons]
    change (clearedMemory start (m.write64 (tableWord start row) 0#64) (row + 1) count).cells _ = _
    rw [ih _ _ (by omega) (by omega)]
    apply write64_cells_outside
    intro j hj
    rw [tableWord, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact offsetDifferent _ (by omega) (by omega) (by omega)

/-- The selected clear loop initializes every byte of the active table. -/
theorem clearBytes {start : Call} (m : Memory) (row count i : Nat)
    (first : 8 * row ≤ i) (last : i < 8 * (row + count)) (fits : row + count ≤ 4096) :
    (clearedMemory start m row count).read8 (start.scratch + BitVec.ofNat 64 i) = 0#8 := by
  induction count generalizing m row with
  | zero => omega
  | succ count ih =>
    unfold clearedMemory
    rw [List.range'_succ, List.foldl_cons]
    change (clearedMemory start (m.write64 (tableWord start row) 0#64) (row + 1) count).read8 _ = _
    by_cases inner : i < 8 * (row + 1)
    · have prior := clearOutside start (m.write64 (tableWord start row) 0#64)
        (row + 1) count i inner (by omega)
      unfold Arm64.Memory.read8
      rw [prior]
      change (m.write64 (tableWord start row) 0#64).read8 _ = _
      have address : tableWord start row + BitVec.ofNat 64 (i - 8 * row) =
          start.scratch + BitVec.ofNat 64 i := by
        rw [tableWord, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_sub_of_le first]
      simpa only [address] using byteZero m (tableWord start row) (i - 8 * row) (by omega)
    · apply ih <;> omega

theorem clearSlots {start : Call} (m : Memory) {level : Nat} (valid : level ≤ 6)
    {index : Nat} (inside : index < tableCapacity level) :
    (clearedMemory start m 0 (tableRows level)).read16 (tableSlot start index) = 0#16 := by
  have rows := tableRows_size valid
  have fits := (tableRows_bounds valid).2
  have low := clearBytes (start := start) m 0 (tableRows level) (2 * index) (by omega) (by omega) (by omega)
  have high := clearBytes (start := start) m 0 (tableRows level) (2 * index + 1) (by omega) (by omega) (by omega)
  simp only [Arm64.Memory.read16, tableSlot]
  rw [show (1#64 : Addr) = BitVec.ofNat 64 1 by rfl, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.add_zero, low, high]
  rfl

private theorem storeHalf (m : Memory) (a : Addr) (v : BitVec 16) :
    writeByteList m (storeBytes (n := 2) a v) =
      (m.write8 a (v.extractLsb' 0 8)).write8 (a + 1#64) (v.extractLsb' 8 8) := by
  simp [writeByteList, storeBytes, List.ofFn_succ, BitVec.ofNat_add]

private theorem reloadByte (m : Memory) (a b : Addr) (v : BitVec 8) :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  by_cases same : b = a <;> simp [Arm64.Memory.read8, Arm64.Memory.write8, same]

theorem table_store_frame {start : Call} (entry : Entry image start) (m : Memory)
    {i : Nat} (index : i < 16384) (v : BitVec 16) (a : Addr)
    (outside : ¬start.scratchRegion.contains a 1) :
    (writeByteList m (storeBytes (n := 2) (tableSlot start i) v)).cells a = m.cells a := by
  have owned : start.scratchRegion.contains (tableSlot start i) 2 :=
    Snappy.ReadLength.RISCV64.containsOffset (entry.regions start.scratchRegion (by simp))
      (by change 2 * i + 2 ≤ 32768; omega) (by decide)
  have mapped := entry.regions start.scratchRegion (by simp)
  have apart0 : a ≠ tableSlot start i := by
    intro same
    apply outside
    rw [same]
    have lane := (Snappy.GetUncompressedLength.RISCV64.containedAt mapped owned (i := 0) (by decide)).2
    simpa only [BitVec.add_zero] using lane
  have apart1 : a ≠ tableSlot start i + 1#64 := by
    intro same
    apply outside
    rw [same]
    exact (Snappy.GetUncompressedLength.RISCV64.containedAt mapped owned (i := 1) (by decide)).2
  simp [storeHalf, Arm64.Memory.write8, apart0, apart1]

theorem table_store_same (start : Call) (m : Memory) (i : Nat) (v : BitVec 16) :
    (writeByteList m (storeBytes (n := 2) (tableSlot start i) v)).read16 (tableSlot start i) = v := by
  let a := tableSlot start i
  have different : a ≠ a + 1#64 := by
    intro equal
    have bits := (BitVec.add_right_inj a).mp ((BitVec.add_zero a).trans equal)
    exact (by decide : (0#64 : Addr) ≠ 1#64) bits
  change (writeByteList m (storeBytes (n := 2) a v)).read16 a = v
  simp only [storeHalf, Arm64.Memory.read16, BitVec.add_zero,
    reloadByte, ↓reduceIte, ite_eq_right different]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

theorem table_store_other (start : Call) (m : Memory) {i j : Nat} (v : BitVec 16)
    (hi : i < 16384) (hj : j < 16384) (other : j ≠ i) :
    (writeByteList m (storeBytes (n := 2) (tableSlot start i) v)).read16 (tableSlot start j) =
      m.read16 (tableSlot start j) := by
  have addresses (x y : Nat) (hx : x < 2) (hy : y < 2) :
      tableSlot start j + BitVec.ofNat 64 x ≠ tableSlot start i + BitVec.ofNat 64 y := by
    simp only [tableSlot, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact offsetDifferent _ (by omega) (by omega) (by omega)
  have h00 : tableSlot start j ≠ tableSlot start i := by simpa using addresses 0 0 (by decide) (by decide)
  have h01 : tableSlot start j ≠ tableSlot start i + 1#64 := by simpa using addresses 0 1 (by decide) (by decide)
  have h10 : tableSlot start j + 1#64 ≠ tableSlot start i := by simpa using addresses 1 0 (by decide) (by decide)
  have h11 : tableSlot start j + 1#64 ≠ tableSlot start i + 1#64 := addresses 1 1 (by decide) (by decide)
  simp only [storeHalf, Arm64.Memory.read16, BitVec.add_zero, reloadByte,
    ite_eq_right h00, ite_eq_right h01, ite_eq_right h10, ite_eq_right h11]

def ValidTable (start : Call) (m : Memory) (level position : Nat) : Prop :=
  ∀ i < tableCapacity level, (m.read16 (tableSlot start i)).toNat < position

theorem cleared_valid {start : Call} (m : Memory) {level : Nat} (valid : level ≤ 6) :
    ValidTable start (clearedMemory start m 0 (tableRows level)) level 1 := by
  intro i hi
  rw [clearSlots m valid hi]
  decide

theorem table_store_valid {start : Call} {m : Memory} {level previous position i : Nat}
    (valid : level ≤ 6) (prior : ValidTable start m level previous)
    (slot : i < tableCapacity level) (age : previous ≤ position) (fits : position < 65536) :
    ValidTable start (writeByteList m (storeBytes (n := 2) (tableSlot start i) (BitVec.ofNat 16 position)))
      level (position + 1) := by
  intro j hj
  by_cases same : j = i
  · subst j
    rw [table_store_same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    omega
  · have cap := (tableCapacity_bounds valid).2
    rw [table_store_other start m _ (by omega) (by omega) same]
    exact Nat.lt_of_lt_of_le (prior j hj) (by omega)

end Snappy.CompressBlock.RISCV64
