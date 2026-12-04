import SnappyProofs.CompressBlock.ARM64Probe
import SnappyProofs.CompressBlock.CandidateTable
import SnappyProofs.CompressBlock.SearchSchedule

namespace Snappy.CompressBlock.ARM64
open Arm64
open SnappyProofs.ARM64Memory

/-- Source and scratch extents used by the probe loop, with fixed byte
ownership and all actual read/write grants. -/
structure ProbeLayout (base : Addr) (m : Memory) (src table : Addr) (n slots : Nat) : Prop where
  sourceRead : ∀ i, i + 4 ≤ n → m.canRead (src + BitVec.ofNat 64 i) 4 = true
  slotRead : ∀ i < slots, m.canRead (slotAddress table i) 2 = true
  slotWrite : ∀ i < slots, m.canWrite (slotAddress table i) 2 = true
  codeSafe : ∀ i < slots, ∀ k < 2, OutsideCode base (slotAddress table i + BitVec.ofNat 64 k)
  separate : ∀ i < n, ∀ j < slots, ∀ k < 2,
    src + BitVec.ofNat 64 i ≠ slotAddress table j + BitVec.ofNat 64 k

private theorem write_byte_keeps_readable (m : Memory) (writeAt readAt : Addr)
    (value : BitVec 8) (count : Nat) (valid : m.canRead readAt count = true) :
    (m.write8 writeAt value).canRead readAt count = true := by
  unfold Memory.canRead at valid ⊢
  rw [Bool.and_eq_true] at valid ⊢
  obtain ⟨perm, noLazy⟩ := valid
  refine ⟨(allPerm_eq (fun a => write8_perm m writeAt a value) _ _ _).trans perm, ?_⟩
  clear perm
  induction count generalizing readAt with
  | zero => rfl
  | succ count ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true] at noLazy ⊢
    refine ⟨?_, ih _ noLazy.2⟩
    by_cases equal : readAt = writeAt
    · subst writeAt
      cases h : m.rawPerm readAt <;> simp [Memory.isLazyFree, Memory.write8, h]
    · simpa [Memory.isLazyFree, Memory.write8, equal] using noLazy.1

theorem write_half_keeps_readable (m : Memory) (writeAt readAt : Addr)
    (value : BitVec 16) (count : Nat) (valid : m.canRead readAt count = true) :
    (m.write16 writeAt value).canRead readAt count = true := by
  unfold Memory.write16
  iterate 2 apply write_byte_keeps_readable
  exact valid

private theorem write_half_keeps_writable (m : Memory) (writeAt readAt : Addr)
    (value : BitVec 16) (count : Nat) :
    (m.write16 writeAt value).canWrite readAt count = m.canWrite readAt count :=
  allPerm_eq (by intro a; simp only [Memory.write16, write8_perm]) _ _ _

theorem ProbeLayout.afterHalf {base src table : Addr} {m : Memory} {n slots : Nat}
    (before : ProbeLayout base m src table n slots) (writeAt : Addr) (value : BitVec 16) :
    ProbeLayout base (m.write16 writeAt value) src table n slots :=
  ⟨fun i hi => write_half_keeps_readable _ _ _ _ _ (before.sourceRead i hi),
    fun i hi => write_half_keeps_readable _ _ _ _ _ (before.slotRead i hi),
    fun i hi => (write_half_keeps_writable _ _ _ _ _).trans (before.slotWrite i hi),
    before.codeSafe, before.separate⟩

theorem write_half_outside (m : Memory) (dest a : Addr) (value : BitVec 16)
    (outside : ∀ k < 2, a ≠ dest + BitVec.ofNat 64 k) :
    (m.write16 dest value).cells a = m.cells a := by
  simp only [Memory.write16, Memory.write8, outside 0 (by decide), outside 1 (by decide), ↓reduceIte]

theorem ProbeLayout.source_afterHalf {base src table : Addr} {m : Memory} {n slots cursor : Nat}
    (before : ProbeLayout base m src table n slots) (valid : cursor < slots) (value : BitVec 16) :
    ∀ i < n, (m.write16 (slotAddress table cursor) value).cells (src + BitVec.ofNat 64 i) =
      m.cells (src + BitVec.ofNat 64 i) :=
  fun i hi => write_half_outside m (slotAddress table cursor) _ value
    (fun k hk => before.separate i hi cursor valid k hk)

theorem hash_slot_address (s : State) :
    hashSlot s = slotAddress (s.readReg64 .x1) (s.readReg64 .x11).toNat := by
  unfold hashSlot slotAddress
  congr 1

theorem candidate_value (s : State) :
    (probeCandidate s).toNat = candidateAt s.mem (s.readReg64 .x1) (s.readReg64 .x11).toNat := by
  unfold probeCandidate candidateAt
  rw [hash_slot_address]
  exact BitVec.toNat_setWidth_of_le (by decide)

theorem probe_memory_writes_slot (s : State) :
    probeMemory s = s.mem.write16 (slotAddress (s.readReg64 .x1) (s.readReg64 .x11).toNat)
      (BitVec.ofNat 16 (s.readReg64 .x14).toNat) := by
  unfold probeMemory
  rw [hash_slot_address, BitVec.ofNat_toNat]

theorem probeAccess_of_layout {base : Addr} {s : State} {slots : Nat}
    (layout : ProbeLayout base s.mem (s.readReg64 .x3) (s.readReg64 .x1) (s.readReg64 .x4).toNat slots)
    (mapped : (s.readReg64 .x11).toNat < slots)
    (activeFits : (s.readReg64 .x14).toNat + 4 ≤ (s.readReg64 .x4).toNat)
    (nextFits : (nextProbe s).toNat + 4 ≤ (s.readReg64 .x4).toNat)
    (candidateFits : (probeCandidate s).toNat + 4 ≤ (s.readReg64 .x4).toNat) :
    ProbeAccess s := by
  have tableRead : s.mem.canRead (hashSlot s) 2 = true := by
    rw [hash_slot_address]
    exact layout.slotRead _ mapped
  have tableWrite : s.mem.canWrite (hashSlot s) 2 = true := by
    rw [hash_slot_address]
    exact layout.slotWrite _ mapped
  have dataRead (a : Addr) (fit : a.toNat + 4 ≤ (s.readReg64 .x4).toNat) :
      (probeMemory s).canRead (s.readReg64 .x3 + a) 4 = true := by
    have rd := layout.sourceRead a.toNat fit
    rw [BitVec.ofNat_toNat] at rd
    unfold probeMemory
    exact write_half_keeps_readable _ _ _ _ _ rd
  exact ⟨tableRead, tableWrite, dataRead _ nextFits, dataRead _ activeFits, dataRead _ candidateFits⟩


theorem probe_preserves_image {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (first : OutsideCode base (hashSlot s)) (second : OutsideCode base (hashSlot s + 1#64)) :
    HasImage base (probeMemory s) := by
  unfold probeMemory Memory.write16
  exact write_byte_preserves_image (write_byte_preserves_image loaded (by rwa [BitVec.add_zero])) second

end Snappy.CompressBlock.ARM64
