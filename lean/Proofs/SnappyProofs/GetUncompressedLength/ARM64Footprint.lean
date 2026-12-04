import SnappyProofs.GetUncompressedLength.ARM64Complete

namespace Snappy.GetUncompressedLength.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Access Event Region containsOffset pairAccess)

def DataWithin (start : Invocation) (event : Event) : Prop :=
  (∀ read ∈ event.reads, start.place.header.contains read ∨ start.place.payload.contains read ∨
    start.place.stack.contains read) ∧
  (∀ write ∈ event.writes, start.place.output.contains write ∨ start.place.stack.contains write)

private theorem contains_trans {outer inner : Region} {access : Access}
    (first : outer.contains ⟨inner.base, inner.size⟩) (second : inner.contains access) :
    outer.contains access := by
  change outer.base.toNat ≤ inner.base.toNat ∧
    inner.base.toNat + inner.size ≤ outer.base.toNat + outer.size at first
  unfold Region.contains at second ⊢
  omega

private theorem stack_word {start : Invocation} (entry : Entry start) (i : Nat) (within : i + 8 ≤ 128) :
    start.place.stack.contains ⟨stackBase start.cpu + BitVec.ofNat 64 i, 8⟩ := by
  have frame : start.place.stack.base = stackBase start.cpu := congrArg Region.base entry.stackPlacement
  rw [← frame]
  exact containsOffset (stackRoom entry) (by rwa [stackRoom_size entry]) (by decide)

private theorem stack_pair {start : Invocation} (entry : Entry start) (i : Nat) (within : i + 16 ≤ 128)
    {access : Access} (member : access ∈ pairAccess (stackBase start.cpu + BitVec.ofNat 64 i)) :
    start.place.stack.contains access := by
  simp only [pairAccess, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact stack_word entry i (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_word entry (i + 8) (by omega)

private theorem header_word {start : Invocation} (entry : Entry start) (i : Nat) (within : i + 8 ≤ 24) :
    start.place.header.contains ⟨start.place.header.base + BitVec.ofNat 64 i, 8⟩ := by
  exact containsOffset (entry.valid start.place.header (by simp))
    (Nat.le_trans within entry.headerSize) (by decide)

private theorem result_word {start : Invocation} (entry : Entry start) :
    start.place.output.contains ⟨start.place.output.base, 8⟩ := by
  simpa using containsOffset (entry.valid start.place.output (by simp))
    (i := 0) entry.outputSize (by decide)

private theorem noData {start : Invocation} {event : Event}
    (reads : event.reads = []) (writes : event.writes = []) : DataWithin start event := by
  simp [DataWithin, reads, writes]

private theorem writes_pair {start : Invocation} {event : Event} (entry : Entry start)
    (offset : Nat) (within : offset + 16 ≤ 128) (reads : event.reads = [])
    (writes : event.writes = pairAccess (stackBase start.cpu + BitVec.ofNat 64 offset)) :
    DataWithin start event := by
  refine ⟨by simp [reads], ?_⟩
  intro item member
  rw [writes] at member
  exact Or.inr (stack_pair entry offset within member)

private theorem reads_pair {start : Invocation} {event : Event} (entry : Entry start)
    (offset : Nat) (within : offset + 16 ≤ 128)
    (reads : event.reads = pairAccess (stackBase start.cpu + BitVec.ofNat 64 offset))
    (writes : event.writes = []) : DataWithin start event := by
  refine ⟨?_, by simp [writes]⟩
  intro item member
  rw [reads] at member
  exact Or.inr (Or.inr (stack_pair entry offset within member))

private theorem reads_header {start : Invocation} {event : Event} (entry : Entry start)
    (offset : Nat) (within : offset + 8 ≤ 24)
    (reads : event.reads = [⟨start.place.header.base + BitVec.ofNat 64 offset, 8⟩])
    (writes : event.writes = []) : DataWithin start event := by
  refine ⟨?_, by simp [writes]⟩
  intro item member
  rw [reads, List.mem_singleton] at member
  subst item
  exact Or.inl (header_word entry offset within)

private theorem reads_stack_word {start : Invocation} {event : Event} (entry : Entry start)
    (offset : Nat) (within : offset + 8 ≤ 128)
    (reads : event.reads = [⟨stackBase start.cpu + BitVec.ofNat 64 offset, 8⟩])
    (writes : event.writes = []) : DataWithin start event := by
  refine ⟨?_, by simp [writes]⟩
  intro item member
  rw [reads, List.mem_singleton] at member
  subst item
  exact Or.inr (Or.inr (stack_word entry offset within))

private theorem writes_result {start : Invocation} {event : Event} (entry : Entry start)
    (reads : event.reads = []) (writes : event.writes = [⟨start.place.output.base, 8⟩]) :
    DataWithin start event := by
  refine ⟨by simp [reads], ?_⟩
  intro item member
  rw [writes, List.mem_singleton] at member
  subst item
  exact Or.inl (result_word entry)

set_option maxRecDepth 8192 in
private theorem prefix_data {start : Invocation} (entry : Entry start) {event : Event}
    (member : event ∈ (invocationPrefix start).map (observedProjection start.place.code)) :
    DataWithin start event := by
  rw [List.mem_map] at member
  obtain ⟨row, present, rfl⟩ := member
  simp only [invocationPrefix, preludePublic, publicSchedule, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply writes_pair entry 0 (by decide) rfl
    change pairAccess (stackBase start.cpu) = pairAccess (stackBase start.cpu + 0#64)
    simp
  · exact noData rfl rfl
  · exact writes_pair entry 16 (by decide) rfl rfl
  · exact writes_pair entry 32 (by decide) rfl rfl
  · exact writes_pair entry 48 (by decide) rfl rfl
  · exact writes_pair entry 64 (by decide) rfl rfl
  · exact writes_pair entry 80 (by decide) rfl rfl
  · exact noData rfl rfl
  · exact reads_header entry 8 (by decide) rfl rfl
  · exact noData rfl rfl
  · exact reads_header entry 16 (by decide) rfl rfl
  · exact writes_pair entry 96 (by decide) rfl rfl
  · exact noData rfl rfl
  · exact noData rfl rfl
  · exact noData rfl rfl

set_option maxRecDepth 8192 in
private theorem tail_data {start : Invocation} (entry : Entry start) {event : Event}
    (member : event ∈ (invocationTail start).map (observedProjection start.place.code)) :
    DataWithin start event := by
  rw [List.mem_map] at member
  obtain ⟨row, present, rfl⟩ := member
  unfold invocationTail at present
  rcases List.mem_append.mp present with result | restores
  · by_cases success : (SnappyReference.readLength start.place.bytes).isSome = true
    · simp only [success, ite_true, publicSchedule, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at result
      rcases result with rfl | rfl | rfl
      · exact noData rfl rfl
      · exact reads_stack_word entry 112 (by decide) rfl rfl
      · exact writes_result entry rfl rfl
    · simp only [ite_eq_right success, publicSchedule, List.map_cons, List.map_nil, List.mem_singleton] at result
      subst row
      exact noData rfl rfl
  · simp only [epiloguePublic, publicSchedule, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at restores
    rcases restores with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact reads_pair entry 80 (by decide) rfl rfl
    · exact reads_pair entry 64 (by decide) rfl rfl
    · exact reads_pair entry 48 (by decide) rfl rfl
    · exact reads_pair entry 32 (by decide) rfl rfl
    · exact reads_pair entry 16 (by decide) rfl rfl
    · apply reads_pair entry 0 (by decide) _ rfl
      change pairAccess (stackBase start.cpu) = pairAccess (stackBase start.cpu + 0#64)
      simp
    · exact noData rfl rfl

private theorem helper_data (verified : SnappyProofs.Equal Snappy.ReadLength.ARM64.contract)
    {start : Invocation} (entry : Entry start) {event : Event}
    (member : event ∈ Snappy.ReadLength.ARM64.expectedTrace (beforeCall start)) : DataWithin start event := by
  have admitted := establishes_reader_entry entry
  obtain ⟨_, run, _⟩ := Snappy.ReadLength.ARM64.callWitness admitted
  obtain ⟨_, _, footprint, _, _⟩ := verified.correct admitted run
  obtain ⟨_, reads, writes⟩ := footprint.1 event member
  refine ⟨?_, ?_⟩
  · intro access present
    rcases reads access present with span | payload
    · exact Or.inr (Or.inr (contains_trans (span_in_stack entry) span))
    · exact Or.inr (Or.inl payload)
  · intro access present
    exact Or.inr (contains_trans (length_in_stack entry) (writes access present))

theorem invocation_data (verified : SnappyProofs.Equal Snappy.ReadLength.ARM64.contract)
    {start : Invocation} (entry : Entry start) {event : Event} (member : event ∈ invocationTrace start) :
    DataWithin start event := by
  unfold invocationTrace at member
  rcases List.mem_append.mp member with first | tail
  · rcases List.mem_append.mp first with head | helper
    · exact prefix_data entry head
    · exact helper_data verified entry helper
  · exact tail_data entry tail

end Snappy.GetUncompressedLength.ARM64
