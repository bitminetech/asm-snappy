import SnappyProofs.UncompressBlock.ARM64Permissions

namespace Snappy.UncompressBlock.ARM64

open Arm64

/-- A restricted memory can remove permissions, discard inaccessible byte
values, and make previously unwritten output unreadable. Every permitted
operation in it is also permitted against the original allocation. -/
structure MemoryRefines (restricted original : Memory) : Prop where
  read : ∀ address, (restricted.perm address).r = true → (original.perm address).r = true
  write : ∀ address, (restricted.perm address).w && !(restricted.perm address).x = true →
    (original.perm address).w && !(original.perm address).x = true
  execute : ∀ address, (restricted.perm address).x = true → (original.perm address).x = true
  initialized : ∀ address, (restricted.perm address).r = true →
    restricted.isLazyFree address = false → original.isLazyFree address = false
  bytes : ∀ address, ((restricted.perm address).r = true ∧ restricted.isLazyFree address = false) ∨
    (restricted.perm address).x = true → restricted.read8 address = original.read8 address

theorem noLazy_bytes (memory : Memory) (base : Address) (count : Nat) :
    memory.allNoLazyFree base count = true ↔
      ∀ index < count, memory.isLazyFree (base + BitVec.ofNat 64 index) = false := by
  induction count generalizing base with
  | zero => simp [Memory.allNoLazyFree]
  | succ count ih =>
    rw [Memory.allNoLazyFree, Bool.and_eq_true, ih]
    constructor
    · intro both index valid
      cases index with
      | zero => simpa using both.1
      | succ index =>
        have tail := both.2 index (by omega)
        simpa only [Nat.succ_eq_add_one, BitVec.ofNat_add, BitVec.add_assoc,
          BitVec.add_comm (BitVec.ofNat 64 index) 1#64] using tail
    · intro every
      refine ⟨?_, fun index valid => ?_⟩
      · simpa using every 0 (by omega)
      · simpa only [Nat.succ_eq_add_one, BitVec.ofNat_add, BitVec.add_assoc,
          BitVec.add_comm (BitVec.ofNat 64 index) 1#64] using every (index + 1) (by omega)

theorem MemoryRefines.readable {restricted original : Memory} (related : MemoryRefines restricted original)
    {base : Address} {width : Nat} (granted : restricted.canRead base width = true) :
    original.canRead base width = true ∧
      ∀ lane < width, restricted.read8 (base + BitVec.ofNat 64 lane) = original.read8 (base + BitVec.ofNat 64 lane) := by
  simp only [Memory.canRead, Bool.and_eq_true, perm_bytes, noLazy_bytes] at granted ⊢
  refine ⟨⟨fun index valid => related.read _ (granted.1 index valid),
    fun index valid => related.initialized _ (granted.1 index valid) (granted.2 index valid)⟩,
    fun index valid => related.bytes _ (.inl ⟨granted.1 index valid, granted.2 index valid⟩)⟩

theorem MemoryRefines.executable {restricted original : Memory} (related : MemoryRefines restricted original)
    {base : Address} {width : Nat} (granted : restricted.canExec base width = true) :
    original.canExec base width = true ∧
      ∀ lane < width, restricted.read8 (base + BitVec.ofNat 64 lane) = original.read8 (base + BitVec.ofNat 64 lane) := by
  rw [Memory.canExec, perm_bytes] at granted
  refine ⟨(perm_bytes original _ _ _).mpr (fun lane valid => related.execute _ (granted lane valid)),
    fun lane valid => related.bytes _ (.inr (granted lane valid))⟩

theorem MemoryRefines.writable {restricted original : Memory} (related : MemoryRefines restricted original)
    {base : Address} {width : Nat} (granted : restricted.canWrite base width = true) :
    original.canWrite base width = true := by
  simp only [Memory.canWrite, perm_bytes] at granted ⊢
  exact fun lane valid => related.write _ (granted lane valid)

theorem readSized_eq_of_lanes {small big : Memory} {base : Address} (size : MemWidth) (signed : Bool)
    (values : ∀ lane < size.bytes, small.read8 (base + BitVec.ofNat 64 lane) = big.read8 (base + BitVec.ofNat 64 lane)) :
    small.readSized size signed base = big.readSized size signed base := by
  cases size with
  | B8 =>
    have byte := values 0 (by decide)
    change small.read8 (base + 0#64) = big.read8 (base + 0#64) at byte
    simp only [BitVec.add_zero] at byte
    simp [Memory.readSized, byte]
  | H16 =>
    have lane0 : small.read8 (base + 0#64) = big.read8 (base + 0#64) := values 0 (by decide)
    have lane1 : small.read8 (base + 1#64) = big.read8 (base + 1#64) := values 1 (by decide)
    simp only [Memory.readSized, Memory.read16, lane0, lane1]
  | W32 =>
    have lane0 : small.read8 (base + 0#64) = big.read8 (base + 0#64) := values 0 (by decide)
    have lane1 : small.read8 (base + 1#64) = big.read8 (base + 1#64) := values 1 (by decide)
    have lane2 : small.read8 (base + 2#64) = big.read8 (base + 2#64) := values 2 (by decide)
    have lane3 : small.read8 (base + 3#64) = big.read8 (base + 3#64) := values 3 (by decide)
    simp only [Memory.readSized, Memory.read32, lane0, lane1, lane2, lane3]
  | X64 =>
    have lane0 : small.read8 (base + 0#64) = big.read8 (base + 0#64) := values 0 (by decide)
    have lane1 : small.read8 (base + 1#64) = big.read8 (base + 1#64) := values 1 (by decide)
    have lane2 : small.read8 (base + 2#64) = big.read8 (base + 2#64) := values 2 (by decide)
    have lane3 : small.read8 (base + 3#64) = big.read8 (base + 3#64) := values 3 (by decide)
    have lane4 : small.read8 (base + 4#64) = big.read8 (base + 4#64) := values 4 (by decide)
    have lane5 : small.read8 (base + 5#64) = big.read8 (base + 5#64) := values 5 (by decide)
    have lane6 : small.read8 (base + 6#64) = big.read8 (base + 6#64) := values 6 (by decide)
    have lane7 : small.read8 (base + 7#64) = big.read8 (base + 7#64) := values 7 (by decide)
    simp only [Memory.readSized, Memory.read64, lane0, lane1, lane2, lane3, lane4, lane5, lane6, lane7]

theorem written_permission (memory : Memory) (dest address : Address) (byte : BitVec 8) :
    (memory.write8 dest byte).perm address = memory.perm address := by
  by_cases same : address = dest
  · subst address
    cases cell : memory.cells dest with
    | none => simp [Memory.write8, Memory.perm, Memory.rawPerm, cell]
    | some item =>
      rcases item with ⟨permissions, old⟩
      cases permissions <;> simp [Memory.write8, Memory.perm, Memory.rawPerm, Perm.rwx, cell]
  · simp [Memory.write8, Memory.perm, same]

private theorem write_initializes (memory : Memory) (dest : Address) (byte : BitVec 8) :
    (memory.write8 dest byte).isLazyFree dest = false := by
  cases cell : memory.rawPerm dest <;> simp [Memory.write8, Memory.isLazyFree, cell]

theorem MemoryRefines.write8 {restricted original : Memory} (related : MemoryRefines restricted original)
    (address : Address) (byte : BitVec 8) :
    MemoryRefines (restricted.write8 address byte) (original.write8 address byte) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [written_permission] using related.read
  · simpa only [written_permission] using related.write
  · simpa only [written_permission] using related.execute
  · intro lane read initialized
    by_cases atWrite : lane = address
    · subst lane
      exact write_initializes original address byte
    · simp only [Memory.write8, Memory.isLazyFree, ite_eq_right atWrite] at initialized ⊢
      exact related.initialized lane (by simpa only [written_permission] using read) initialized
  · intro lane visible
    by_cases atWrite : lane = address
    · subst lane
      simp [Memory.write8, Memory.read8]
    · simp only [written_permission] at visible
      simp only [Memory.write8, Memory.isLazyFree, ite_eq_right atWrite] at visible
      simpa only [Memory.write8, Memory.read8, ite_eq_right atWrite] using related.bytes lane visible

theorem MemoryRefines.writeSized {restricted original : Memory} (related : MemoryRefines restricted original)
    (size : MemWidth) (address value : Address) :
    MemoryRefines (restricted.writeSized size address value) (original.writeSized size address value) := by
  cases size <;> unfold Memory.writeSized Memory.write16 Memory.write32 Memory.write64
  all_goals repeat' apply MemoryRefines.write8
  all_goals exact related

theorem sized_permissions (memory : Memory) (size : MemWidth) (base address value : Address) :
    (memory.writeSized size base value).perm address = memory.perm address := by
  cases size <;> simp [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64, written_permission]

theorem writeSized_outside_cells (memory : Memory) (size : MemWidth) (base address value : Address)
    (outside : ¬ Region base size.bytes address) :
    (memory.writeSized size base value).cells address = memory.cells address := by
  have neq (lane : Nat) (inside : lane < size.bytes) :
      address ≠ base + BitVec.ofNat 64 lane := fun eq => outside ⟨lane, inside, eq⟩
  cases size with
  | B8 =>
    have lane0 : address ≠ base := by simpa using neq 0 (by decide)
    simp [Memory.writeSized, Memory.write8, lane0]
  | H16 =>
    have lane0 : address ≠ base + 0#64 := neq 0 (by decide)
    have lane1 : address ≠ base + 1#64 := neq 1 (by decide)
    simp only [Memory.writeSized, Memory.write16, Memory.write8, ite_eq_right lane0, ite_eq_right lane1]
  | W32 =>
    have lane0 : address ≠ base + 0#64 := neq 0 (by decide)
    have lane1 : address ≠ base + 1#64 := neq 1 (by decide)
    have lane2 : address ≠ base + 2#64 := neq 2 (by decide)
    have lane3 : address ≠ base + 3#64 := neq 3 (by decide)
    simp only [Memory.writeSized, Memory.write32, Memory.write8, ite_eq_right lane0, ite_eq_right lane1,
      ite_eq_right lane2, ite_eq_right lane3]
  | X64 =>
    have lane0 : address ≠ base + 0#64 := neq 0 (by decide)
    have lane1 : address ≠ base + 1#64 := neq 1 (by decide)
    have lane2 : address ≠ base + 2#64 := neq 2 (by decide)
    have lane3 : address ≠ base + 3#64 := neq 3 (by decide)
    have lane4 : address ≠ base + 4#64 := neq 4 (by decide)
    have lane5 : address ≠ base + 5#64 := neq 5 (by decide)
    have lane6 : address ≠ base + 6#64 := neq 6 (by decide)
    have lane7 : address ≠ base + 7#64 := neq 7 (by decide)
    simp only [Memory.writeSized, Memory.write64, Memory.write8, ite_eq_right lane0, ite_eq_right lane1,
      ite_eq_right lane2, ite_eq_right lane3, ite_eq_right lane4, ite_eq_right lane5,
      ite_eq_right lane6, ite_eq_right lane7]

end Snappy.UncompressBlock.ARM64
