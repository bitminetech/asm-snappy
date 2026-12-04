import SnappyProofs.Compress.X86_64Chunk
import SnappyProofs.Compress.X86_64Scope

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Extent ContainsByte DataTrace CallReadByte TightCallWriteByte
  InitialKnown WrittenBytes KnownAfter ReadHistory inputExtent descriptorExtent cursorExtent
  returnExtent stackExtent tableExtent tightOutputExtent)

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

theorem writable_work {s : Invocation} {a : Val} (inside : s.place.workingStack.contains a) :
    Writable s a := .inl (stack_work_contains inside)

theorem writable_table {s : Invocation} {a : Val} (capacity : 32776 ≤ s.place.scratchCapacity)
    (inside : s.place.table.contains a) : Writable s a :=
  .inr (.inl ⟨inside, capacity⟩)

theorem writable_output {s : Invocation} {a : Val} {offset size : Nat}
    (outside : 8 ≤ offset) (capacity : offset + size ≤ s.place.outputCapacity)
    (touch : ContainsByte (s.place.target + BitVec.ofNat 64 offset) size a) :
    Writable s a := by
  obtain ⟨i, inside, hit⟩ := touch
  apply Or.inr
  apply Or.inr
  refine ⟨offset - 8 + i, by change _ < s.place.outputCapacity - 8; omega, ?_⟩
  rw [hit, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  change _ = s.place.target + BitVec.ofNat 64 8 + BitVec.ofNat 64 (offset - 8 + i)
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2
  omega

theorem EncoderLayout.descriptor_work {s : Invocation} {ready : Cpu} {position length written : Nat}
    (a : EncoderLayout s ready position length written) {address : Val}
    (hit : (descriptorExtent ready).contains address) : s.place.workingStack.contains address := by
  rw [a.descriptor_slice] at hit
  exact slice_contains (parent := s.place.workingStack) (offset := 72) (by change 72 + 16 ≤ 104; decide)
    (by simpa only [Placement.workingStack, slice, BitVec.add_zero] using hit)

theorem EncoderLayout.cursor_work {s : Invocation} {ready : Cpu} {position length written : Nat}
    (a : EncoderLayout s ready position length written) {address : Val}
    (hit : (cursorExtent ready).contains address) : s.place.workingStack.contains address := by
  rw [a.cursor_slice] at hit
  exact slice_contains (parent := s.place.workingStack) (offset := 64) (by change 64 + 8 ≤ 104; decide)
    (by simpa only [Placement.workingStack, slice, BitVec.add_zero] using hit)

theorem EncoderLayout.return_work {s : Invocation} {ready : Cpu} {position length written : Nat}
    (a : EncoderLayout s ready position length written) {address : Val}
    (hit : (returnExtent ready).contains address) : s.place.workingStack.contains address := by
  rw [a.return_slice] at hit
  exact slice_contains (parent := s.place.workingStack) (offset := 56) (by change 56 + 8 ≤ 104; decide)
    (by simpa only [Placement.workingStack, slice, BitVec.add_zero] using hit)

theorem EncoderLayout.stack_work {s : Invocation} {ready : Cpu} {position length written : Nat}
    (a : EncoderLayout s ready position length written) {address : Val}
    (hit : (stackExtent ready).contains address) : s.place.workingStack.contains address := by
  rw [a.stack_slice] at hit
  exact slice_contains (parent := s.place.workingStack) (offset := 0) (by change 0 + 56 ≤ 104; decide)
    (by simpa only [Placement.workingStack, slice, BitVec.add_zero] using hit)

theorem EncoderLayout.input_borrowed {s : Invocation} {ready : Cpu} {position length written : Nat}
    (a : EncoderLayout s ready position length written) {address : Val}
    (hit : (inputExtent ready).contains address) : Borrowed s address := by
  rw [a.input_slice] at hit
  exact .inr (.inl (slice_contains a.inputBound hit))

theorem EncoderLayout.accessWithin {s : Invocation} {ready : Cpu} {position length written : Nat}
    (a : EncoderLayout s ready position length written) {trace : List Access}
    (data : DataTrace (CallReadByte ready) (TightCallWriteByte ready) trace) :
    DataTrace (fun address => Borrowed s address ∨ Writable s address) (Writable s) trace := by
  apply data.weaken
  · rintro address ⟨region, member, hit⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (a.input_borrowed hit)
    · exact .inr (writable_work (a.descriptor_work hit))
    · exact .inr (writable_work (a.cursor_work hit))
    · exact .inr (writable_work (a.return_work hit))
    · rw [a.table_slice] at hit
      exact .inr (writable_table a.scratchBound hit)
    · exact .inr (writable_work (a.stack_work hit))
  · rintro address ⟨region, member, hit⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · rw [a.output_slice] at hit
      exact writable_output (by omega : 8 ≤ 24 + written) a.outputBound hit
    · exact writable_work (a.cursor_work hit)
    · rw [a.table_slice] at hit
      exact writable_table a.scratchBound hit
    · exact writable_work (a.stack_work hit)

theorem args_no_reads {s : Invocation} :
    DataTrace (fun _ => False) (Writable s) (argsTrace s.place.code s.place.localBase) := by
  intro event present
  simp only [argsTrace, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try trivial
  · exact fun i bounded => writable_work (local_word_in_work (i := 8) (by decide) ⟨i, bounded, rfl⟩)
  · exact fun i bounded => writable_work (local_word_in_work (i := 16) (by decide) ⟨i, bounded, rfl⟩)
  · exact fun i bounded => writable_work (link_word_in_work ⟨i, bounded, rfl⟩)

theorem EncoderLayout.args_history {s : Invocation} {ready : Cpu} {position length written : Nat}
    (layout : EncoderLayout s ready position length written) {known : Val → Prop}
    (borrowed : ∀ loc, Borrowed s loc → known loc)
    (cursor : ∀ a, (cursorExtent ready).contains a → known a)
    {trace : List Access} (history : ReadHistory (InitialKnown ready) trace) :
    ReadHistory (KnownAfter known (argsTrace s.place.code s.place.localBase)) trace := by
  apply history.widen
  rintro address (input | descriptor | atCursor | link)
  · exact .inl (borrowed address (layout.input_borrowed input))
  · rw [layout.descriptor_slice] at descriptor
    obtain ⟨i, width, equal⟩ := descriptor
    have pointer : (slice s.place.stack 72 16).base = s.place.localBase + 8#64 := by
      change s.place.entryStack - 152#64 + 72#64 = s.place.entryStack - 88#64 + 8#64
      bv_omega
    change address = (slice s.place.stack 72 16).base + BitVec.ofNat 64 i at equal
    rw [pointer] at equal
    change i < 16 at width
    apply Or.inr
    by_cases first : i < 8
    · exact ⟨s.place.localBase + 8#64, 8, by simp [argsTrace], ⟨i, first, equal⟩⟩
    · refine ⟨s.place.localBase + 16#64, 8, by simp [argsTrace], i - 8, by omega, ?_⟩
      rw [equal]
      have index : BitVec.ofNat 64 i = 8#64 + BitVec.ofNat 64 (i - 8) := by
        change BitVec.ofNat 64 i = BitVec.ofNat 64 8 + _
        rw [BitVec.ofNat_add_ofNat, Nat.add_sub_of_le (by omega : 8 ≤ i)]
      rw [index]
      bv_omega
  · exact .inl (cursor address atCursor)
  · have stackLink : ready.regs.rsp = s.place.localBase - 8#64 := by
      rw [layout.stack, Placement.localBase]
      bv_omega
    change ContainsByte ready.regs.rsp 8 address at link
    rw [stackLink] at link
    exact .inr ⟨s.place.localBase - 8#64, 8, by simp [argsTrace], link⟩

end Snappy.Compress.X86_64
