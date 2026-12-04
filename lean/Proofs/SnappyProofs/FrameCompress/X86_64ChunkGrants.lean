import SnappyProofs.FrameCompress.X86_64CRCGrants
import SnappyProofs.FrameCompress.X86_64VarintGrants
import SnappyProofs.FrameCompress.X86_64RawGrants

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.CompressBlock.X86_64 (ContainsByte Extent)

set_option maxHeartbeats 4000000

def stackWord (s : Invocation) (offset : Nat) : Extent :=
  ⟨s.place.localBase + BitVec.ofNat 64 offset, 8⟩

theorem stackWord_at {s : Invocation} {offset : Nat} :
    stackWord s offset = slice s.place.stack (64 + offset) 8 := by
  change (⟨s.place.entryStack - 88#64 + BitVec.ofNat 64 offset, 8⟩ : Extent) =
    ⟨s.place.entryStack - 152#64 + BitVec.ofNat 64 (64 + offset), 8⟩
  congr 1
  rw [BitVec.ofNat_add]
  bv_omega

theorem read_stack_word {s : Invocation} {known : Val → Prop} {offset width : Nat}
    (inStack : offset + 8 ≤ 88) (sizes : width ≤ 8)
    (seed : ∀ a, (stackWord s offset).contains a → known a) :
    RowGrant s known ⟨.read, s.place.localBase + BitVec.ofNat 64 offset, width⟩ := by
  intro a lane
  have word : (stackWord s offset).contains a := Snappy.CompressBlock.X86_64.ContainsByte.widen lane sizes
  exact .inr ⟨.inl (slice_contains (by change 64 + offset + 8 ≤ 152; omega) (stackWord_at ▸ word)), seed a word⟩

theorem written_stack_zero (s : Invocation) {a : Val} (hit : (stackWord s 0).contains a) :
    WrittenRows (checksumCallTrace s.place.code s.place.localBase) a := by
  have slot : byteOf ⟨.write, s.place.localBase, 8⟩ a := by
    have h : s.place.localBase + BitVec.ofNat 64 0 = s.place.localBase := BitVec.add_zero _
    change ContainsByte s.place.localBase 8 a
    simpa only [stackWord, Extent.contains, h] using hit
  exact ⟨[⟨.fetch, s.place.code + 147#64, 4⟩, ⟨.write, s.place.localBase, 8⟩],
    by unfold checksumCallTrace; simp, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl, slot⟩

theorem written_stack_eight (s : Invocation) {a : Val} (hit : (stackWord s 8).contains a) :
    WrittenRows (checksumCallTrace s.place.code s.place.localBase) a := by
  have slot : byteOf ⟨.write, s.place.localBase + 8#64, 8⟩ a := hit
  exact ⟨[⟨.fetch, s.place.code + 151#64, 5⟩, ⟨.write, s.place.localBase + 8#64, 8⟩],
    by unfold checksumCallTrace; simp, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl, slot⟩

theorem written_crc_return (s : Invocation) {a : Val} (hit : (slice s.place.stack 56 8).contains a) :
    WrittenRows (checksumCallTrace s.place.code s.place.localBase) a := by
  have slot : byteOf ⟨.write, s.place.localBase - 8#64, 8⟩ a := by
    rw [link_address]
    exact hit
  exact ⟨[⟨.fetch, s.place.code + 164#64, 5⟩, ⟨.write, s.place.localBase - 8#64, 8⟩],
    by unfold checksumCallTrace; simp, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl, slot⟩

theorem written_raw_return (s : Invocation) {a : Val} (hit : (slice s.place.stack 56 8).contains a) :
    WrittenRows (encoderCallTrace s.place.code s.place.localBase) a := by
  have slot : byteOf ⟨.write, s.place.localBase - 8#64, 8⟩ a := by
    rw [link_address]
    exact hit
  exact ⟨[⟨.fetch, s.place.code + 232#64, 5⟩, ⟨.write, s.place.localBase - 8#64, 8⟩],
    by unfold encoderCallTrace; simp, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl, slot⟩

theorem written_raw_cursor (s : Invocation) {a : Val} (hit : (stackWord s 24).contains a) :
    WrittenRows (encoderCallTrace s.place.code s.place.localBase) a := by
  have slot : byteOf ⟨.write, s.place.localBase + 24#64, 8⟩ a := hit
  exact ⟨[⟨.fetch, s.place.code + 215#64, 5⟩, ⟨.write, s.place.localBase + 24#64, 8⟩],
    by unfold encoderCallTrace; simp, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl, slot⟩

theorem written_crc_descriptor (s : Invocation) {a : Val} (hit : (slice s.place.stack 64 16).contains a) :
    WrittenRows (checksumCallTrace s.place.code s.place.localBase) a := by
  obtain ⟨i, hi, eq⟩ := hit
  change i < 16 at hi
  have base : (slice s.place.stack 64 16).base = s.place.localBase := (descriptor_address s).symm
  rw [base] at eq
  by_cases first : i < 8
  · exact written_stack_zero s ⟨i, first, by simpa [stackWord] using eq⟩
  · apply written_stack_eight s
    have diff := congrArg (BitVec.ofNat 64) (show 8 + (i - 8) = i by omega)
    rw [← BitVec.ofNat_add_ofNat] at diff
    exact ⟨i - 8, by change i - 8 < 8; omega, by
      change a = s.place.localBase + 8#64 + BitVec.ofNat 64 (i - 8)
      rw [eq, BitVec.add_assoc, diff]⟩

theorem written_crc_result (s : Invocation) (position width : Nat) {a : Val}
    (hit : (stackWord s 16).contains a) :
    WrittenRows ((crcSchedule s.place position (chunkBytes s position width)).map checksumAccesses) a := by
  unfold crcSchedule
  rw [List.map_append, WrittenRows.append, List.map_append, WrittenRows.append]
  apply Or.inr
  apply Or.inr
  let writeRow := Snappy.Crc32c.X86_64.siteEvent (crcBase s.place.code)
    (s.place.localBase - 8#64) 62 3 [] [⟨s.place.localBase + 16#64, 8⟩]
  refine ⟨checksumAccesses writeRow, ?_, ⟨.write, s.place.localBase + 16#64, 8⟩, ?_, rfl, hit⟩
  · exact List.mem_map_of_mem (by simp [writeRow, Snappy.Crc32c.X86_64.suffixEvents])
  · simp [writeRow, checksumAccesses, Snappy.Crc32c.X86_64.siteEvent]

theorem grant_preamble_entry (s : Invocation) {known : Val → Prop}
    (seed : ∀ a, (stackWord s 8).contains a → known a) :
    Grants s known (preambleEntryTrace s.place.code s.place.localBase) := by
  apply grants_fixed
  intro row occurs event seen
  simp only [preambleEntryTrace, List.mem_cons, List.not_mem_nil, or_false] at occurs
  rcases occurs with rfl | rfl
  · simp only [List.mem_singleton] at seen
    subst event
    exact fetch_wrapper (i := 169) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact fetch_wrapper (i := 176) (by decide)
    · exact read_stack_word (offset := 8) (by decide) (by decide) seed

theorem grant_advance (s : Invocation) {known : Val → Prop}
    (seed : ∀ a, (stackWord s 8).contains a → known a) :
    Grants s known (advanceTrace s.place.code s.place.localBase) := by
  apply grants_fixed
  intro row occurs event seen
  simp only [advanceTrace, List.mem_cons, List.not_mem_nil, or_false] at occurs
  rcases occurs with rfl | rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact fetch_wrapper (i := 422) (by decide)
    · exact read_stack_word (offset := 8) (by decide) (by decide) seed
  · simp only [List.mem_singleton] at seen
    subst event
    exact fetch_wrapper (i := 427) (by decide)


theorem grant_select (s : Invocation) {known : Val → Prop}
    (size : ∀ a, (stackWord s 8).contains a → known a)
    (crc : ∀ a, (stackWord s 16).contains a → known a)
    (cursor : ∀ a, (stackWord s 24).contains a → known a) :
    Grants s known (selectTrace s.place.code s.place.localBase) := by
  apply grants_fixed
  intro row occurs event seen
  simp only [selectTrace, List.mem_cons, List.not_mem_nil, or_false] at occurs
  rcases occurs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  · subst event
    exact fetch_wrapper (i := 237) (by decide)
  · rcases seen with rfl | rfl
    · exact fetch_wrapper (i := 244) (by decide)
    · exact read_stack_word (offset := 24) (by decide) (by decide) cursor
  · subst event
    exact fetch_wrapper (i := 249) (by decide)
  · rcases seen with rfl | rfl
    · exact fetch_wrapper (i := 252) (by decide)
    · exact read_stack_word (offset := 8) (by decide) (by decide) size
  · subst event
    exact fetch_wrapper (i := 257) (by decide)
  · subst event
    exact fetch_wrapper (i := 260) (by decide)
  · subst event
    exact fetch_wrapper (i := 264) (by decide)
  · rcases seen with rfl | rfl
    · exact fetch_wrapper (i := 267) (by decide)
    · exact read_stack_word (offset := 16) (by decide) (by decide) crc
  · subst event
    exact fetch_wrapper (i := 271) (by decide)
  · subst event
    exact fetch_wrapper (i := 274) (by decide)

theorem grant_chosen_header (s : Invocation) {known : Val → Prop} {cursor : Nat}
    (kind : CopyKind) (size : ∀ a, (stackWord s 8).contains a → known a)
    (fits : cursor + 8 ≤ s.place.outputCapacity) :
    Grants s known (chosenHeaderTrace s.place cursor kind) := by
  have tail : s.place.target + BitVec.ofNat 64 cursor + 4#64 = s.place.target + BitVec.ofNat 64 (cursor + 4) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  cases kind
  · unfold chosenHeaderTrace compressed_header_trace
    apply grants_fixed
    intro row occurs event seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at occurs
    rcases occurs with rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    · subst event
      exact fetch_wrapper (i := 276) (by decide)
    · subst event
      exact fetch_wrapper (i := 280) (by decide)
    · rcases seen with rfl | rfl
      · exact fetch_wrapper (i := 283) (by decide)
      · exact write_output (offset := cursor) (by omega)
    · rcases seen with rfl | rfl
      · exact fetch_wrapper (i := 286) (by decide)
      · rw [tail]; exact write_output (offset := cursor + 4) (by omega)
    · subst event
      exact fetch_wrapper (i := 289) (by decide)
  · unfold chosenHeaderTrace uncompressed_header_trace
    apply grants_fixed
    intro row occurs event seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at occurs
    rcases occurs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    · rcases seen with rfl | rfl
      · exact fetch_wrapper (i := 344) (by decide)
      · exact read_stack_word (offset := 8) (by decide) (by decide) size
    · subst event
      exact fetch_wrapper (i := 349) (by decide)
    · subst event
      exact fetch_wrapper (i := 353) (by decide)
    · subst event
      exact fetch_wrapper (i := 356) (by decide)
    · rcases seen with rfl | rfl
      · exact fetch_wrapper (i := 359) (by decide)
      · exact write_output (offset := cursor) (by omega)
    · rcases seen with rfl | rfl
      · exact fetch_wrapper (i := 362) (by decide)
      · rw [tail]; exact write_output (offset := cursor + 4) (by omega)
    · subst event
      exact fetch_wrapper (i := 365) (by decide)
    · subst event
      exact fetch_wrapper (i := 369) (by decide)

theorem grant_chosen_join (s : Invocation) (kind : CopyKind) {known : Val → Prop} :
    Grants s known (chosenJoinTrace s.place kind) := by
  cases kind
  · apply grants_fixed
    intro row occurs event seen
    simp only [chosenJoinTrace, List.mem_singleton] at occurs
    subst row
    simp only [List.mem_singleton] at seen
    subst event
    exact fetch_wrapper (i := 342) (by decide)
  · exact Grants.nil s _

end Snappy.FrameCompress.X86_64
