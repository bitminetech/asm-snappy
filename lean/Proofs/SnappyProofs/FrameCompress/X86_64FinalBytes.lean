import SnappyProofs.FrameCompress.X86_64SavedFrame
import SnappyProofs.FrameCompress.X86_64Iteration

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.CompressBlock.X86_64 (ContainsByte Extent read_saved_word word_write_frame
  preserve_read_outside_writeN spanBytes)
open EthLib.Networking.Snappy (streamIdentifier)

theorem preserved_target_range {s : Invocation} {offset count position cursor : Nat}
    {before after : Cpu} {trace framed chunks} (entry : Entry s)
    (loop : LoopDone s before after position cursor framed chunks trace)
    (start : offset + count ≤ cursor) (room : cursor ≤ s.place.outputCapacity) :
    ∀ i < count, after.mem.read (targetAt s offset + BitVec.ofNat 64 i) =
      before.mem.read (targetAt s offset + BitVec.ofNat 64 i) := by
  intro i inRange
  have bound : offset + i < s.place.outputCapacity := by omega
  rw [target_add]
  have here : s.place.output.contains (targetAt s (offset + i)) :=
    ⟨offset + i, by change _ < max s.place.outputCapacity 8; omega, rfl⟩
  apply loop.unchanged
  · rintro (work | stack)
    · exact entry.separatedScratch s.place.output (by simp) _ work here
    · exact entry.separatedStack s.place.output (by simp) _
        (slice_contains (by change _ ≤ 152; decide) stack) here
  · rintro ⟨j, hj, eq⟩
    rw [target_add] at eq
    have mapped := loop.capacity
    have move := target_indices (Nat.le_of_lt bound) (by omega : cursor + j ≤ s.place.outputCapacity) entry eq
    omega

theorem stream_after_loop {s : Invocation} {initialized before done : Cpu} {framed : List UInt8}
    {chunks : Nat} {events : List Observation} (entry : Entry s)
    (p : PrefixResult s initialized) (opened : SuccessfulStart s initialized before)
    (loop : LoopDone s before done 0 34 framed chunks events) :
    spanBytes done.mem (targetAt s 24) (streamIdentifier ++ framed).length = streamIdentifier ++ framed := by
  have left : streamIdentifier.length = 10 := rfl
  have published : 34 ≤ s.place.outputCapacity := by have := loop.capacity; omega
  apply List.ext_getElem (by simp [spanBytes])
  intro i li ri
  simp only [spanBytes, List.getElem_ofFn]
  by_cases initial : i < streamIdentifier.length
  · rw [List.getElem_append_left initial]
    have lane : i < 10 := left ▸ initial
    have one := preserved_target_range (offset := 24) (count := 10) entry loop (by decide) published i lane
    have wants := streamIdentifier_exact opened p i initial
    exact (congrArg UInt8.ofBitVec (one.trans wants)).trans (UInt8.ofBitVec_toBitVec _)
  · have outside : streamIdentifier.length ≤ i := by omega
    rw [List.getElem_append_right outside]
    have jfits : i - streamIdentifier.length < framed.length := by
      rw [List.length_append] at ri
      omega
    have key : targetAt s 24 + BitVec.ofNat 64 i =
        targetAt s 34 + BitVec.ofNat 64 (i - streamIdentifier.length) := by
      rw [target_add, target_add, show 34 = 24 + 10 by decide, Nat.add_assoc, ← left,
        Nat.add_sub_cancel' outside]
    rw [key, loop.contents _ jfits]

theorem publication_span {s : Invocation} {before after : Cpu}
    (shown : Published s.place.code before after) (target : before.regs.r14 = s.place.target) :
    CellsOutside before.mem after.mem (ContainsByte (targetAt s 8) 16) := by
  rw [shown.mem, publishedMemory, target]
  have one (a : Val) (hit : ContainsByte (s.place.target + 8#64) 8 a) :
      ContainsByte (targetAt s 8) 16 a := by
    obtain ⟨i, hi, eq⟩ := hit
    exact ⟨i, by omega, eq⟩
  have two (a : Val) (hit : ContainsByte (s.place.target + 16#64) 8 a) :
      ContainsByte (targetAt s 8) 16 a := by
    obtain ⟨i, hi, eq⟩ := hit
    refine ⟨8 + i, by omega, ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change a = s.place.target + 8#64 + 8#64 + BitVec.ofNat 64 i
    rw [BitVec.add_assoc s.place.target 8#64 8#64]
    exact eq
  exact (CellsOutside.store (width := .q) (value := 24#64) one).trans
    (CellsOutside.store (width := .q) (value := publishedLength before) two)

theorem publication_words {s : Invocation} {before after : Cpu}
    (shown : Published s.place.code before after) (target : before.regs.r14 = s.place.target) :
    after.mem.readSize .q (s.place.target + 8#64) = 24#64 ∧
      after.mem.readSize .q (s.place.target + 16#64) = publishedLength before := by
  rw [shown.mem, publishedMemory, target]
  constructor
  · rw [word_write_frame, read_saved_word]
    intro i hi ⟨j, hj, written⟩
    bv_omega
  · rw [read_saved_word]

theorem publication_preserves_stream {s : Invocation} {before after : Cpu} {length : Nat}
    (entry : Entry s) (shown : Published s.place.code before after)
    (target : before.regs.r14 = s.place.target) (inside : 24 + length ≤ s.place.outputCapacity) :
    spanBytes after.mem (targetAt s 24) length = spanBytes before.mem (targetAt s 24) length := by
  apply Snappy.CompressBlock.X86_64.spanBytes_eq_of_reads
  intro i hi
  apply publication_span shown target
  rintro ⟨j, hj, eq⟩
  rw [target_add, target_add] at eq
  have small : 8 + j ≤ s.place.outputCapacity := by omega
  have big : 24 + i ≤ s.place.outputCapacity := by omega
  have same := target_indices big small entry eq
  omega

end Snappy.FrameCompress.X86_64
