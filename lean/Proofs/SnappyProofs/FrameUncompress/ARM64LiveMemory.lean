import SnappyProofs.FrameUncompress.ARM64Regions

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region containsOffset)

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

theorem regionLane {r : Region} (valid : r.valid) {a : Addr} {width : Nat}
    (area : r.contains ⟨a, width⟩) {i : Nat} (inside : i < width) :
    r.contains ⟨a + BitVec.ofNat 64 i, 1⟩ := by
  change r.base.toNat ≤ a.toNat ∧ a.toNat + width ≤ r.base.toNat + r.size at area
  have endWithin : r.base.toNat + r.size ≤ 2 ^ 64 := valid
  change r.base.toNat ≤ (a + BitVec.ofNat 64 i).toNat ∧
    (a + BitVec.ofNat 64 i).toNat + 1 ≤ r.base.toNat + r.size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem MemoryFrame.writeWord {s : Invocation} {m : Memory} {r : Region} {dest : Addr}
    (frame : MemoryFrame s m) (entry : Entry s) (own : r ∈ mutableRegions s)
    (slot : r.contains ⟨dest, 8⟩) (value : Addr) : MemoryFrame s (m.write64 dest value) := by
  have valid := entry.valid r (List.mem_append_right _ own)
  refine ⟨?_, ?_, ?_⟩
  · intro a out
    refine (write64_cells_outside m dest a value ?_).trans (frame.cells a out)
    intro i within aliasing
    exact out ⟨r, own, aliasing.symm ▸ regionLane valid slot within⟩
  · intro a
    exact (write64_perm m dest a value).trans (frame.permissions a)
  · intro a n read
    exact write64_keeps_readable _ _ _ _ _ (frame.readable a n read)

private theorem codeAgreement {s : Invocation} {m : Memory} (entry : Entry s) (frame : MemoryFrame s m)
    {r : Region} (code : r ∈ codeRegions s) {a : Addr} (inside : r.contains ⟨a, 1⟩) :
    m.cells a = s.cpu.mem.cells a := by
  apply frame.cells
  rintro ⟨target, owned, overlaps⟩
  exact regionPointDisjoint (entry.writesSeparate target owned r (List.mem_append_left _ code)) overlaps inside

private theorem fetchAgreement {s : Invocation} {m : Memory} (entry : Entry s) (frame : MemoryFrame s m)
    {r : Region} (code : r ∈ codeRegions s) {i : Nat} (within : i + 4 ≤ r.size) :
    m.read32 (r.base + BitVec.ofNat 64 i) =
      s.cpu.mem.read32 (r.base + BitVec.ofNat 64 i) := by
  apply read32_eq_of_cells
  intro lane small
  have area : r.contains ⟨r.base + BitVec.ofNat 64 i, 4⟩ :=
    containsOffset (entry.valid r (List.mem_append_left _ (List.mem_append_left _ code))) within (by decide)
  exact codeAgreement entry frame code
    (regionLane (entry.valid r (List.mem_append_left _ (List.mem_append_left _ code))) area small)

theorem MemoryFrame.codes {s : Invocation} {m : Memory} (entry : Entry s) (frame : MemoryFrame s m) :
    CodeImages s m := by
  have exec (wherePC : Addr) : m.canExec wherePC 4 = s.cpu.mem.canExec wherePC 4 :=
    allPerm_eq frame.permissions _ _ _
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i
    obtain ⟨aligned, execution, word⟩ := entry.loaded.wrapper i
    have fit := i.isLt
    change i.val < 144 at fit
    have equality := fetchAgreement entry frame (r := wrapperRegion s) (by simp [codeRegions]) (i := 4 * i.val)
      (by change 4 * i.val + 4 ≤ 576; omega)
    exact ⟨aligned, (exec _).trans execution, equality.trans word⟩
  · intro i
    obtain ⟨aligned, execution, word⟩ := entry.loaded.reader i
    have fit := i.isLt
    change i.val < 24 at fit
    have equality := fetchAgreement entry frame (r := readerRegion s) (by simp [codeRegions]) (i := 4 * i.val)
      (by change 4 * i.val + 4 ≤ 96; omega)
    exact ⟨aligned, (exec _).trans execution, equality.trans word⟩
  · intro i fit
    obtain ⟨aligned, execution, word⟩ := entry.loaded.block i fit
    change i < 95 at fit
    have equality := fetchAgreement entry frame (r := blockRegion s) (by simp [codeRegions]) (i := 4 * i)
      (by change 4 * i + 4 ≤ 380; omega)
    exact ⟨aligned, (exec _).trans execution, equality.trans word⟩
  · intro i
    obtain ⟨aligned, execution, word⟩ := entry.loaded.checksum.code i
    have fit := i.isLt
    change i.val < 20 at fit
    have equality := fetchAgreement entry frame (r := checksumRegion s) (by simp [codeRegions]) (i := 4 * i.val)
      (by change 4 * i.val + 4 ≤ 80; omega)
    exact ⟨aligned, (exec _).trans execution, equality.trans word⟩
  · intro i
    obtain ⟨aligned, readable, word⟩ := entry.loaded.checksum.table i
    let tablePC := crcBase s.code + BitVec.ofNat 64 (Snappy.Crc32c.ARM64.tableOffset + 4 * i.val)
    have valid := entry.valid (tableRegion s) (by simp [borrowedRegions])
    have original : tablePC = (tableRegion s).base + BitVec.ofNat 64 (4 * i.val) := by
      simp [tablePC, tableRegion, BitVec.ofNat_add, BitVec.add_assoc]
    have place := containsOffset valid (i := 4 * i.val) (width := 4)
      (by have := i.isLt; change 4 * i.val + 4 ≤ 1024; omega) (by decide)
    rw [← original] at place
    have equal : m.read32 tablePC = s.cpu.mem.read32 tablePC := by
      apply read32_eq_of_cells
      intro lane small
      exact frame.borrowed entry (region := tableRegion s) (by simp [borrowedRegions]) (regionLane valid place small)
    exact ⟨aligned, frame.readable _ _ readable, equal.trans word⟩

/-- Owned freshly initialized writes retain every existing read grant. -/
theorem MemoryFrame.initialize {s : Invocation} {before after : Memory} {changed : Addr → Prop}
    (prior : MemoryFrame s before) (mutable : ∀ a, changed a → MutableByte s a)
    (untouched : ∀ a, ¬changed a → after.cells a = before.cells a)
    (unchanged : ∀ a, after.perm a = before.perm a)
    (initialized : ∀ a, changed a → after.isLazyFree a = false) : MemoryFrame s after := by
  refine ⟨?_, fun a => (unchanged a).trans (prior.permissions a), ?_⟩
  · intro a outside
    exact (untouched a (fun member => outside (mutable a member))).trans (prior.cells a outside)
  · intro address width granted
    have priorRead := prior.readable address width granted
    unfold Memory.canRead at priorRead ⊢
    rw [Bool.and_eq_true] at priorRead ⊢
    refine ⟨(allPerm_eq unchanged _ _ _).trans priorRead.1, ?_⟩
    apply (Snappy.UncompressBlock.ARM64.stable_bytes after address width).mpr
    intro i within
    let cell := address + BitVec.ofNat 64 i
    change after.isLazyFree cell = false
    by_cases touched : changed cell
    · exact initialized cell touched
    · have same := untouched cell touched
      have beforeReady := (Snappy.UncompressBlock.ARM64.stable_bytes before address width).mp priorRead.2 i within
      simpa only [Memory.isLazyFree, same] using beforeReady

end Snappy.FrameUncompress.ARM64
