import SnappyProofs.UncompressBlock.ARM64TransferBytes

namespace Snappy.UncompressBlock.ARM64

open Arm64

def PermissionsUnchanged (initial current : State) : Prop :=
  ∀ address, current.mem.perm address = initial.mem.perm address

theorem perm_bytes (memory : Memory) (test : Option Perm → Bool) (base : Address) (count : Nat) :
    memory.allPerm test base count = true ↔
      ∀ index < count, test (memory.perm (base + BitVec.ofNat 64 index)) = true := by
  induction count generalizing base with
  | zero => simp [Memory.allPerm]
  | succ count ih =>
    rw [Memory.allPerm, Bool.and_eq_true, ih]
    constructor
    · intro both index valid
      cases index with
      | zero => simpa using both.1
      | succ index =>
        have tail := both.2 index (by omega)
        simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using tail
    · intro bytes
      refine ⟨by simpa using bytes 0 (by omega), ?_⟩
      intro index valid
      have tail := bytes (index + 1) (by omega)
      simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using tail

theorem stable_bytes (memory : Memory) (base : Address) (count : Nat) :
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
        simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using tail
    · intro bytes
      refine ⟨by simpa using bytes 0 (by omega), ?_⟩
      intro index valid
      have tail := bytes (index + 1) (by omega)
      simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using tail

@[local simp]
private theorem byte_write_perm (memory : Memory) (base address : Address) (byte : BitVec 8) :
    (memory.write8 base byte).perm address = memory.perm address := by
  by_cases eq : base = address
  · subst base
    cases cell : memory.cells address with
    | none => simp [Memory.write8, Memory.perm, Memory.rawPerm, cell]
    | some item =>
      rcases item with ⟨perm, payload⟩
      cases perm <;> simp [Memory.write8, Memory.perm, Memory.rawPerm, Perm.rwx, cell]
  · simp [Memory.write8, Memory.perm, Ne.symm eq]

@[local simp]
private theorem byte_write_initialized (memory : Memory) (address : Address) (byte : BitVec 8) :
    (memory.write8 address byte).isLazyFree address = false := by
  cases cell : memory.cells address with
  | none => simp [Memory.write8, Memory.isLazyFree, Memory.rawPerm, cell]
  | some item =>
    rcases item with ⟨permission, payload⟩
    cases permission <;> simp [Memory.write8, Memory.isLazyFree, Memory.rawPerm, cell]

private theorem byte_write_stays_readable (memory : Memory) (base address : Address) (byte : BitVec 8)
    (prior : memory.isLazyFree address = false) :
    (memory.write8 base byte).isLazyFree address = false := by
  by_cases eq : base = address
  · subst base
    simp
  · simpa [Memory.write8, Memory.isLazyFree, Ne.symm eq] using prior

theorem Transfer.preserve_permissions {initial current : State} (transfer : Transfer)
    (prior : PermissionsUnchanged initial current) :
    PermissionsUnchanged initial (transfer.after current) := by
  intro address
  rcases transfer with ⟨literal, wide⟩
  cases wide <;> simpa [Transfer.after, Transfer.size, Memory.writeSized, Memory.write64] using prior address

theorem output_window_writable {initial current : State} (entry : CallEntry initial)
    (permissions : PermissionsUnchanged initial current) {offset width : Nat}
    (fits : offset + width ≤ outputSize initial) :
    current.mem.canWrite (outputBase initial + BitVec.ofNat 64 offset) width = true := by
  apply (perm_bytes current.mem (fun p => p.w && !p.x) _ _).mpr
  intro lane inside
  rw [permissions, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (perm_bytes initial.mem (fun p => p.w && !p.x) _ _).mp entry.outputWritable
    (offset + lane) (by omega)

private theorem Transfer.stable_old_byte (transfer : Transfer) (current : State) (address : Address)
    (prior : current.mem.isLazyFree address = false) :
    (transfer.after current).mem.isLazyFree address = false := by
  rcases transfer with ⟨literal, wide⟩
  cases wide <;>
    simp only [Transfer.after, Transfer.size, ite_true, ite_false, Bool.false_eq_true,
      Memory.writeSized, Memory.write64] <;>
    repeat' first | exact prior | apply byte_write_stays_readable

private theorem Transfer.stable_new_byte (transfer : Transfer) (current : State) (lane : Nat)
    (inside : lane < transfer.size.bytes) :
    (transfer.after current).mem.isLazyFree (outputCursor current + BitVec.ofNat 64 lane) = false := by
  rcases transfer with ⟨literal, wide⟩
  cases wide
  · change lane < 1 at inside
    obtain rfl : lane = 0 := by omega
    simp [Transfer.after, Transfer.size, Memory.writeSized]
  · change lane < 8 at inside
    have lanes : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 ∨ lane = 4 ∨ lane = 5 ∨ lane = 6 ∨ lane = 7 := by omega
    rcases lanes with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Transfer.after, Transfer.size, ite_true, Memory.writeSized, Memory.write64] <;>
      repeat' first | apply byte_write_initialized | apply byte_write_stays_readable

/-- The next copy may read any produced byte. Writes cancel any pending
lazy reclaim for the new bytes, and neither disturb old bytes' readability
nor install new normalized permissions. -/
theorem Transfer.extends_initialized {initial current : State} (entry : CallEntry initial)
    (transfer : Transfer) (permissions : PermissionsUnchanged initial current) (produced : Nat)
    (prior : current.mem.canRead (outputBase initial) produced = true)
    (cursor : outputCursor current = outputBase initial + BitVec.ofNat 64 produced)
    (fits : produced + transfer.size.bytes ≤ outputSize initial) :
    (transfer.after current).mem.canRead (outputBase initial) (produced + transfer.size.bytes) = true := by
  have perms := transfer.preserve_permissions permissions
  unfold Memory.canRead
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_, ?_⟩
  · apply (perm_bytes _ (·.r) _ _).mpr
    intro index inside
    rw [perms]
    exact (perm_bytes initial.mem (·.r) _ _).mp entry.outputReadable index (by omega)
  · apply (stable_bytes _ _ _).mpr
    intro index inside
    by_cases written : index < produced
    · exact transfer.stable_old_byte current _
        ((stable_bytes _ _ _).mp (Bool.and_eq_true_iff.mp prior).2 index written)
    · let lane := index - produced
      have small : lane < transfer.size.bytes := by
        change index - produced < transfer.size.bytes
        omega
      have addressEq : outputBase initial + BitVec.ofNat 64 index =
          outputCursor current + BitVec.ofNat 64 lane := by
        rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        dsimp [lane]
        omega
      rw [addressEq]
      exact transfer.stable_new_byte current lane small

end Snappy.UncompressBlock.ARM64
