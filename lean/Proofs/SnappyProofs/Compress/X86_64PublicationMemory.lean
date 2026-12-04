import SnappyProofs.Compress.X86_64Publish
import SnappyProofs.Compress.X86_64LoopState
import SnappyProofs.Compress.X86_64ReturnFrame

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Extent ContainsByte read_saved_word readWord_stable word_write_frame
  preserve_read_outside_writeN spanBytes spanBytes_eq_of_reads)

set_option maxRecDepth 32768
set_option maxHeartbeats 14000000

theorem Published.frame {base : Val} {before after : Cpu} (published : Published base before after)
    {a : Val} (offset : ¬ContainsByte (before.regs.r14 + 8#64) 8 a)
    (count : ¬ContainsByte (before.regs.r14 + 16#64) 8 a) :
    after.mem.read a = before.mem.read a := by
  rw [published.mem]
  unfold publishedMemory
  change ((before.mem.writeN _ _ 8).writeN _ _ 8).read a = _
  rw [preserve_read_outside_writeN _ _ _ _ _ count, preserve_read_outside_writeN _ _ _ _ _ offset]

theorem bounded_output_slot {s : Invocation} {offset count : Nat} (fits : offset + count ≤ s.place.outputCapacity)
    {a : Val} (hit : ContainsByte (s.place.target + BitVec.ofNat 64 offset) count a) :
    s.place.output.contains a :=
  slice_contains (parent := s.place.output) (offset := offset) (Nat.le_trans fits (Nat.le_max_left _ _)) hit

theorem output_slots_disjoint {s : Invocation} (entry : Entry s) {head width tail count : Nat}
    (capacity : tail + count ≤ s.place.outputCapacity) (separate : head + width ≤ tail) :
    (slice s.place.output head width).separate (slice s.place.output tail count) :=
  slice_disjoint (Nat.le_trans capacity (Nat.le_max_left _ _)) (entry.mapped s.place.output (by simp)) separate

private theorem preserved_word {s : Invocation} (entry : Entry s) {offset stored size : Nat}
    (capacity : stored + size ≤ s.place.outputCapacity) (separate : offset + 8 ≤ stored) {i : Nat} (lane : i < 8) :
    ¬ContainsByte (s.place.target + BitVec.ofNat 64 stored) size
      (s.place.target + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) :=
  output_slots_disjoint entry capacity separate _ ⟨i, lane, rfl⟩

theorem published_words {s : Invocation} (entry : Entry s) {before after : Cpu}
    (published : Published s.place.code before after) (output : before.regs.r14 = s.place.target)
    (capacity : 24 ≤ s.place.outputCapacity) :
    after.mem.readSize .q (s.place.target + 8#64) = 24#64 ∧
      after.mem.readSize .q (s.place.target + 16#64) = publishedLength before := by
  rw [published.mem]
  unfold publishedMemory
  rw [output, read_saved_word, word_write_frame, read_saved_word]
  · exact ⟨rfl, rfl⟩
  · exact fun i inside => preserved_word entry (offset := 8) (stored := 16) (size := 8)
      capacity (by decide) inside

theorem published_cap {s : Invocation} (entry : Entry s) {before after : Cpu}
    (published : Published s.place.code before after) (output : before.regs.r14 = s.place.target)
    (capacity : 24 ≤ s.place.outputCapacity) :
    after.mem.readSize .q s.place.target = before.mem.readSize .q s.place.target := by
  apply readWord_stable
  intro i inside
  apply published.frame
  · rw [output]
    have safe := preserved_word entry (offset := 0) (stored := 8) (size := 8) (by omega) (by decide) inside
    simpa using safe
  · rw [output]
    have safe := preserved_word entry (offset := 0) (stored := 16) (size := 8) capacity (by decide) inside
    simpa using safe

theorem result_count {s : Invocation} {cpu : Cpu} {position : Nat} {elements : List UInt8}
    (state : LoopState s cpu position elements) :
    publishedLength cpu = BitVec.ofNat 64 (producedBytes s.place elements).length := by
  unfold publishedLength
  rw [state.regs.sp, state.regs.target, state.cursor, Placement.bodyAt, ← BitVec.ofNat_add_ofNat]
  bv_omega

theorem loop_cap {s : Invocation} {cpu : Cpu} {position : Nat} {elements : List UInt8}
    (entry : Entry s) (state : LoopState s cpu position elements)
    (scratch : 32776 ≤ s.place.scratchCapacity) :
    cpu.mem.readSize .q s.place.target = s.cpu.mem.readSize .q s.place.target := by
  apply readWord_stable
  intro i lane
  let addr := s.place.target + BitVec.ofNat 64 i
  have hit : s.place.output.contains addr := ⟨i, Nat.lt_of_lt_of_le lane (Nat.le_max_right _ _), rfl⟩
  obtain ⟨stack, table⟩ := entry.output_away_from_work scratch hit
  have head : (slice s.place.output 0 8).contains addr := ⟨i, lane, by simp [slice, Placement.output, addr]⟩
  have body : ¬ContainsByte s.place.body (producedBytes s.place elements).length addr :=
    output_slots_disjoint entry (head := 0) (width := 8) (tail := 24) state.capacity (by decide) _ head
  exact (state.memory _ (by rintro (work | written | dest); exact stack work; exact table written; exact body dest)).trans
    (saved_outside entry (fun x => entry.separatedStack s.place.output (by simp) _ x hit))

theorem loop_saved {s : Invocation} {cpu : Cpu} {position : Nat} {elements : List UInt8}
    (entry : Entry s) (state : LoopState s cpu position elements)
    (scratch : 32776 ≤ s.place.scratchCapacity) : SavedAt s cpu := by
  refine ⟨?_, ?_⟩
  · intro a saved
    apply state.memory
    have placed := stack_saved_contains saved
    rintro (work | table | out)
    · exact slice_disjoint (parent := s.place.stack) (start := 0) (len := 104) (next := 104) (width := 48)
        (by change _ ≤ 152; decide) (entry.mapped s.place.stack (by simp)) (by decide) _ work saved
    · exact entry.separatedStack s.place.workspace (by simp) _ placed (table_in_workspace scratch table)
    · exact entry.separatedStack s.place.output (by simp) _ placed
        (bounded_output_slot state.capacity out)
  · intro a address
    exact state.memory _ (entry.borrowed_unchanged (region := s.place.returnSlot)
      (by simp [Placement.borrowed]) scratch state.capacity address)

theorem Published.saved {s : Invocation} {before after : Cpu} (entry : Entry s)
    (publish : Published s.place.code before after) (kept : SavedAt s before)
    (target : before.regs.r14 = s.place.target) (capacity : 24 ≤ s.place.outputCapacity) : SavedAt s after := by
  have away (addr : Val) (outside : ¬s.place.output.contains addr) : after.mem.read addr = before.mem.read addr := by
    apply publish.frame <;> rw [target]
    · exact fun hit => outside (bounded_output_slot (offset := 8) (count := 8) (by omega) hit)
    · exact fun hit => outside (bounded_output_slot (offset := 16) (count := 8) capacity hit)
  refine ⟨?_, ?_⟩
  · intro addr saved
    exact (away addr (fun overlap => entry.separatedStack s.place.output (by simp) _ (stack_saved_contains saved) overlap)).trans
      (kept.1 _ saved)
  · intro addr link
    exact (away addr (fun overlap =>
      entry.separatedTarget s.place.returnSlot (by simp [Placement.borrowed]) _ overlap link)).trans (kept.2 _ link)

theorem Published.body_kept {s : Invocation} (entry : Entry s) {before after : Cpu}
    (published : Published s.place.code before after) (target : before.regs.r14 = s.place.target)
    {len : Nat} (fits : 24 + len ≤ s.place.outputCapacity) :
    spanBytes after.mem s.place.body len = spanBytes before.mem s.place.body len := by
  apply spanBytes_eq_of_reads
  intro i inside
  apply published.frame <;> rw [target]
  · exact fun hit => output_slots_disjoint entry (head := 8) (width := 8) (tail := 24) fits (by decide) _
      hit ⟨i, inside, rfl⟩
  · exact fun hit => output_slots_disjoint entry (head := 16) (width := 8) (tail := 24) fits (by decide) _
      hit ⟨i, inside, rfl⟩

end Snappy.Compress.X86_64
