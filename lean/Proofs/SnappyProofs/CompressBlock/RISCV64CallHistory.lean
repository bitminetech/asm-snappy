import SnappyProofs.CompressBlock.RISCV64Setup
import SnappyProofs.CompressBlock.RISCV64Publish

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event containsOffset separatedPoint)
open Snappy.UncompressBlock.RISCV64 (Covers OwnsEvents)
open Snappy.GetUncompressedLength.RISCV64 (containedAt)
open SnappyProofs.ARM64Memory

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def prologueTrace (start : Call) : List Event :=
  Snappy.ReadLength.RISCV64.site start.code 0 2 :: (List.range 11).map (frameSaveEvent start)

theorem slotLane {start : Call} (entry : Entry image start) {slot lane : Nat}
    (slotIn : slot < 11) (laneIn : lane < 8) :
    start.stackRegion.contains (frameAddress start slot + BitVec.ofNat 64 lane) 1 := by
  rw [frameAddress, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact containsOffset (entry.regions start.stackRegion (by simp)) (by change 8 * slot + lane + 1 ≤ 96; omega) (by decide)

theorem frameOutside {start : Call} (entry : Entry image start) {count : Nat} (fit : count ≤ 11)
    (address : Addr) (outside : ¬start.stackRegion.contains address 1) :
    (frameMemory start count).cells address = start.memory.cells address := by
  induction count with
  | zero => rfl
  | succ count ih =>
    unfold frameMemory
    rw [List.range_succ, List.foldl_append]
    change ((frameMemory start count).write64 (frameAddress start count) (start.view.reg savedRegisters[count]!)).cells
      address = _
    have unchanged : ((frameMemory start count).write64 (frameAddress start count)
          (start.view.reg savedRegisters[count]!)).cells address = (frameMemory start count).cells address := by
      apply write64_cells_outside
      intro i hi alias
      apply outside
      rw [alias]
      exact slotLane entry (by omega) hi
    rw [unchanged]
    exact ih (by omega)

theorem savedFrameReadback {start : Call} (entry : Entry image start) {before after : Memory}
    (old : FrameSaved start before)
    (same : ∀ address, start.stackRegion.contains address 1 → after.cells address = before.cells address) :
    FrameSaved start after := by
  intro slot inside
  rw [← old slot inside]
  apply read64_eq_of_cells
  intro lane laneIn
  exact same _ (slotLane entry inside laneIn)

theorem ownsPrologue (start : Call) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (prologueTrace start) := by
  apply OwnsEvents.noWritesNeeded
  intro event listed op used read lane fit
  simp only [prologueTrace, List.mem_cons] at listed
  rcases listed with rfl | inSaves
  · exact (List.not_mem_nil (read_in_data used read)).elim
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp inSaves
    have data := read_in_data used read
    simp only [List.mem_singleton] at data
    subst op
    cases read

theorem prologueCovered (start : Call) {slot lane : Nat} (slotIn : slot < 11) (laneIn : lane < 8) :
    Covers (prologueTrace start) (frameAddress start slot + BitVec.ofNat 64 lane) := by
  have first : Covers [frameSaveEvent start slot] (frameAddress start slot + BitVec.ofNat 64 lane) :=
    store_event_covers laneIn
  obtain ⟨event, seen, write, used, kind, i, fits, address⟩ := first
  obtain rfl := List.mem_singleton.mp seen
  refine ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨slot, List.mem_range.mpr slotIn, rfl⟩),
    write, used, kind, i, fits, address⟩

private theorem descriptorSpans {start : Call} (entry : Entry image start) :
    start.spanRegion.contains start.descriptor 8 ∧ start.spanRegion.contains (start.descriptor + 8#64) 8 := by
  have span := entry.regions start.spanRegion (by simp)
  have first := containsOffset (offset := 0) (width := 8) span (by change 0 + 8 ≤ 16; decide) (by decide)
  have other := containsOffset (offset := 8) (width := 8) span (by change 8 + 8 ≤ 16; decide) (by decide)
  refine ⟨?_, other⟩
  change start.spanRegion.contains start.spanRegion.base 8
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using first

theorem cursorSpan {start : Call} (entry : Entry image start) : start.cursorRegion.contains start.cursor 8 := by
  have first := containsOffset (offset := 0) (width := 8) (entry.regions start.cursorRegion (by simp))
    (by change 0 + 8 ≤ 8; decide) (by decide)
  change start.cursorRegion.contains start.cursorRegion.base 8
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using first

theorem ownsInputs {start : Call} (entry : Entry image start) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (inputTrace start) := by
  have span := entry.regions start.spanRegion (by simp)
  have cursorValid := entry.regions start.cursorRegion (by simp)
  obtain ⟨lo, hi⟩ := descriptorSpans entry
  apply OwnsEvents.noWritesNeeded
  intro event listed op used read lane fit
  simp only [inputTrace, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have data := read_in_data used read
    simp only [List.mem_singleton, List.not_mem_nil] at data
  · subst op
    exact .inl (containedAt span lo fit).2
  · subst op
    exact .inl (containedAt span hi fit).2
  · subst op
    exact .inr (.inr (containedAt cursorValid (cursorSpan entry) fit).2)

theorem ownsPublication (start : Call) (past : List Event)
    (covered : ∀ slot < 11, ∀ lane < 8, Covers past (frameAddress start slot + BitVec.ofNat 64 lane)) :
    OwnsEvents (fun a => Borrowed start a 1) past (publicationTrace start) := by
  apply owns_of_acquired
  intro event listed op used read i fits
  simp only [publicationTrace, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | middle | rfl | rfl
  · have write := read_in_data used read
    obtain rfl := List.mem_singleton.mp write
    cases read
  · exact (List.not_mem_nil (read_in_data used read)).elim
  · obtain ⟨slot, saved, rfl⟩ := List.mem_map.mp middle
    have part := read_in_data used read
    obtain rfl := List.mem_singleton.mp part
    exact .inr (covered slot (List.mem_range.mp saved) i fits)
  · exact (List.not_mem_nil (read_in_data used read)).elim
  · exact (List.not_mem_nil (read_in_data used read)).elim

end Snappy.CompressBlock.RISCV64
