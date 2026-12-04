import SnappyProofs.CompressBlock.ARM64Prefix

namespace Snappy.CompressBlock.ARM64
open Arm64

def slotAddress (base : Addr) (index : Nat) : Addr :=
  base + BitVec.ofNat 64 (2 * index)

def candidateAt (mem : Memory) (base : Addr) (index : Nat) : Nat :=
  (mem.read16 (slotAddress base index)).toNat

/-- Each scratch-table entry names an input position strictly before
the probe currently being considered. -/
def PriorTable (mem : Memory) (base : Addr) (entries current : Nat) : Prop :=
  ∀ i < entries, candidateAt mem base i < current

private theorem read8_written (m : Memory) (a : Addr) (x : BitVec 8) :
    (m.write8 a x).read8 a = x := by
  simp [Memory.read8, Memory.write8]

private theorem read8_untouched (m : Memory) (readAddr writeAddr : Addr) (x : BitVec 8)
    (separate : readAddr ≠ writeAddr) :
    (m.write8 writeAddr x).read8 readAddr = m.read8 readAddr := by
  simp [Memory.read8, Memory.write8, separate]

private theorem read16_written (m : Memory) (a : Addr) (x : BitVec 16) :
    (m.write16 a x).read16 a = x := by
  have other : a ≠ a + 1#64 := by
    intro alias
    have h := (BitVec.add_right_inj a).mp ((BitVec.add_zero a).trans alias)
    exact (by decide : (0#64) ≠ 1#64) h
  have reverse : a + 1#64 ≠ a := fun h => other h.symm
  simp only [Memory.read16, Memory.write16, BitVec.add_zero, read8_written,
    read8_untouched _ _ _ _ other]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

private theorem slot_separation (base : Addr) {i j : Nat} (iFit : i < 16384) (jFit : j < 16384)
    (different : i ≠ j) (a b : Nat) (aFit : a < 2) (bFit : b < 2) :
    slotAddress base i + BitVec.ofNat 64 a ≠ slotAddress base j + BitVec.ofNat 64 b := by
  unfold slotAddress
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
  intro eq
  have nums := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * i + a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * j + b < 2 ^ 64)] at nums
  omega

private theorem load_other_slot (m : Memory) (base : Addr) (i j : Nat) (x : BitVec 16)
    (iFit : i < 16384) (jFit : j < 16384) (different : i ≠ j) :
    (m.write16 (slotAddress base j) x).read16 (slotAddress base i) =
      m.read16 (slotAddress base i) := by
  unfold Memory.read16 Memory.write16
  rw [read8_untouched _ _ _ _ (slot_separation base iFit jFit different 0 1 (by decide) (by decide))]
  rw [read8_untouched _ _ _ _ (slot_separation base iFit jFit different 0 0 (by decide) (by decide))]
  rw [read8_untouched _ _ _ _ (slot_separation base iFit jFit different 1 1 (by decide) (by decide))]
  rw [read8_untouched _ _ _ _ (slot_separation base iFit jFit different 1 0 (by decide) (by decide))]

/-- Replacing one slot by a valid predecessor maintains the table
invariant for the same probe. -/
theorem replace_prior {m : Memory} {base : Addr} {slots value bound index : Nat}
    (tab : PriorTable m base slots bound) (cap : slots ≤ 16384) (mapped : index < slots)
    (fits : value < 65536) (earlier : value < bound) :
    PriorTable (m.write16 (slotAddress base index) (BitVec.ofNat 16 value)) base slots bound := by
  intro i within
  unfold candidateAt
  by_cases same : i = index
  · subst i
    rw [read16_written, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    exact earlier
  · rw [load_other_slot _ _ _ _ _ (by omega) (by omega) same]
    exact tab i within

/-- Replacing one slot with the current probe preserves its predecessor
invariant for any strictly later probe. -/
theorem update_prior {m : Memory} {base : Addr} {slots cursor next index : Nat}
    (tab : PriorTable m base slots cursor) (cap : slots ≤ 16384) (mapped : index < slots)
    (fits : cursor < 65536) (advances : cursor < next) :
    PriorTable (m.write16 (slotAddress base index) (BitVec.ofNat 16 cursor)) base slots next := by
  exact replace_prior (fun i hi => Nat.lt_trans (tab i hi) advances) cap mapped fits advances

theorem initialized_prior {m : Memory} {base : Addr} {slots cursor : Nat}
    (zeroed : ∀ i < slots, m.read16 (slotAddress base i) = 0)
    (positive : 0 < cursor) : PriorTable m base slots cursor := by
  intro i within
  unfold candidateAt
  rw [zeroed i within]
  exact positive

end Snappy.CompressBlock.ARM64
