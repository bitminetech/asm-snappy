import SnappyProofs.Uncompress.X86_64Publish

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (containsOffset offsetNat readAfterStore)
open Snappy.GetUncompressedLength.X86_64 (WordDisjoint readOtherWord containsTrans validSubregion readSize_writeSize_q)
open Snappy.UncompressBlock.X86_64 (ByteView)

theorem output_word_apart {s : Invocation} (entry : Entry s) (capacity : 24 ≤ s.place.capacity)
    {left right : Nat} (leftFits : left + 8 ≤ 24) (rightFits : right + 8 ≤ 24)
    (apart : left + 8 ≤ right ∨ right + 8 ≤ left) :
    WordDisjoint (s.place.output + BitVec.ofNat 64 left) (s.place.output + BitVec.ofNat 64 right) := by
  intro i hi j hj equal
  have a := offsetNat entry.outputValid (offset := left+i)
    (by change left + i < max 8 s.place.capacity; omega)
  have b := offsetNat entry.outputValid (offset := right+j)
    (by change right + j < max 8 s.place.capacity; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at equal
  have same := congrArg BitVec.toNat equal
  simp only [Placement.outputRegion] at a b
  rw [a, b] at same
  omega

theorem header_store_read_outside {s : Invocation} (entry : Entry s) (capacity : 24 ≤ s.place.capacity)
    {memory : Mem} {address value : Val} {offset : Nat} (within : offset + 8 ≤ 24)
    (other : ¬s.place.outputRegion.contains address 1) :
    (memory.writeSize .q (s.place.output + BitVec.ofNat 64 offset) value).read address = memory.read address := by
  apply readAfterStore
  intro lane fits equal
  change lane < 8 at fits
  have cover := header_word_in_output entry within capacity
  have valid := validSubregion (inner := ⟨s.place.output + BitVec.ofNat 64 offset, 8⟩) entry.outputValid cover
  have access := containsOffset valid (offset := lane) (width := 1) (by change lane + 1 ≤ 8; omega) (by decide)
  exact other (equal.symm ▸ containsTrans cover access)

private theorem header_store_read_payload {s : Invocation} (entry : Entry s) {n index : Nat}
    (capacity : 24 + n ≤ s.place.capacity) (within : index < n) {offset : Nat} (header : offset + 8 ≤ 24)
    (memory : Mem) (value : Val) :
    (memory.writeSize .q (s.place.output + BitVec.ofNat 64 offset) value).read
      (s.place.output + 24#64 + BitVec.ofNat 64 index) =
        memory.read (s.place.output + 24#64 + BitVec.ofNat 64 index) := by
  apply readAfterStore
  intro lane fits equal
  change lane < 8 at fits
  have payload := offsetNat entry.outputValid (offset := 24+index)
    (by change 24 + index < max 8 s.place.capacity; omega)
  have written := offsetNat entry.outputValid (offset := offset+lane)
    (by change offset + lane < max 8 s.place.capacity; omega)
  have eq : s.place.output + BitVec.ofNat 64 (24+index) =
      s.place.output + BitVec.ofNat 64 (offset+lane) := by
    simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using equal
  have same := congrArg BitVec.toNat eq
  simp only [Placement.outputRegion] at payload written
  rw [payload, written] at same
  omega

def publicationMemory (s : Invocation) (memory : Mem) (length : Val) : Mem :=
  (memory.writeSize .q (s.place.output + 8#64) 24#64).writeSize .q (s.place.output + 16#64) length

theorem published_words {s : Invocation} (entry : Entry s) (capacity : 24 ≤ s.place.capacity)
    (memory : Mem) (length : Val) :
    (publicationMemory s memory length).readSize .q s.place.output = memory.readSize .q s.place.output ∧
    (publicationMemory s memory length).readSize .q (s.place.output + 8#64) = 24#64 ∧
    (publicationMemory s memory length).readSize .q (s.place.output + 16#64) = length := by
  let prior := memory.writeSize .q (s.place.output + 8#64) 24#64
  have fixed1 := readOtherWord memory (value := 24#64)
    (output_word_apart entry capacity (left := 0) (right := 8) (by decide) (by decide) (by decide))
  have fixed2 := readOtherWord prior (value := length)
    (output_word_apart entry capacity (left := 0) (right := 16) (by decide) (by decide) (by decide))
  have head := readOtherWord prior (value := length)
    (output_word_apart entry capacity (left := 8) (right := 16) (by decide) (by decide) (by decide))
  refine ⟨?_, head.trans (readSize_writeSize_q _ _ _), readSize_writeSize_q _ _ _⟩
  simpa [publicationMemory, prior] using fixed2.trans fixed1

theorem published_payload {s : Invocation} {memory : Mem} {bytes : ByteArray} (entry : Entry s)
    (capacity : 24 + bytes.size ≤ s.place.capacity)
    (payload : ByteView memory (s.place.output + 24#64) bytes) (length : Val) :
    ByteView (publicationMemory s memory length) (s.place.output + 24#64) bytes := by
  intro index valid
  unfold publicationMemory
  rw [header_store_read_payload entry capacity valid (offset := 16) (by decide),
    header_store_read_payload entry capacity valid (offset := 8) (by decide)]
  exact payload index valid

theorem published_keeps_stack_word {s : Invocation} {memory : Mem} {offset : Nat} (entry : Entry s)
    (capacity : 24 ≤ s.place.capacity) (within : offset + 8 ≤ 56) (length : Val) :
    (publicationMemory s memory length).readSize .q (s.place.slot offset) =
      memory.readSize .q (s.place.slot offset) := by
  unfold publicationMemory
  rw [readOtherWord _ (output_word_outside_stack entry within (outputOffset := 16) (by decide) capacity)]
  rw [readOtherWord _ (output_word_outside_stack entry within (outputOffset := 8) (by decide) capacity)]

theorem published_keeps_other_byte {s : Invocation} {memory : Mem} {address : Val} (entry : Entry s)
    (capacity : 24 ≤ s.place.capacity) (outside : ¬s.place.outputRegion.contains address 1) (length : Val) :
    (publicationMemory s memory length).read address = memory.read address := by
  unfold publicationMemory
  rw [header_store_read_outside entry capacity (offset := 16) (by decide) outside,
    header_store_read_outside entry capacity (offset := 8) (by decide) outside]

end Snappy.Uncompress.X86_64
