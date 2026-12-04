import SnappyProofs.Uncompress.X86_64Invocation
import SnappyProofs.GetUncompressedLength.X86_64Stack

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Region Site offsetNat containsOffset distinctAddresses readAfterStore)
open Snappy.GetUncompressedLength.X86_64 (WordDisjoint readOtherWord readWordOfBytes)

theorem slot_add (place : Placement) (offset byte : Nat) :
    place.slot offset + BitVec.ofNat 64 byte = place.slot (offset + byte) := by
  simp [Placement.slot, BitVec.ofNat_add, BitVec.add_assoc]

theorem stack_access {s : Invocation} (entry : Entry s) {offset width : Nat}
    (within : offset + width ≤ 56) (positive : 0 < width) :
    s.place.stack.contains (s.place.slot offset) width :=
  containsOffset entry.stackValid within positive

theorem stack_nat {s : Invocation} (entry : Entry s) {offset : Nat} (within : offset < 56) :
    (s.place.slot offset).toNat = s.place.frame.toNat + offset :=
  offsetNat entry.stackValid within

theorem slot_canonical {s : Invocation} (entry : Entry s) {offset : Nat} (within : offset < 56) :
    canonical (s.place.slot offset) = true := entry.stackValid.2 offset within

theorem stack_word_apart {s : Invocation} (entry : Entry s) {a b : Nat}
    (aIn : a + 8 ≤ 56) (bIn : b + 8 ≤ 56) (apart : a + 8 ≤ b ∨ b + 8 ≤ a) :
    WordDisjoint (s.place.slot a) (s.place.slot b) := by
  intro i hi j hj eq
  rw [slot_add, slot_add] at eq
  have na := stack_nat entry (offset := a+i) (by omega)
  have nb := stack_nat entry (offset := b+j) (by omega)
  have same := congrArg BitVec.toNat eq
  rw [na, nb] at same
  omega

theorem word_separate_from_stack {s : Invocation} (entry : Entry s) {other : Region} {address : Val}
    (valid : other.valid) (contained : other.contains address 8)
    (apart : s.place.stack.disjoint other) {offset : Nat} (within : offset + 8 ≤ 56) :
    WordDisjoint address (s.place.slot offset) := by
  intro i hi j hj same
  have wordValid : (⟨address, 8⟩ : Region).valid :=
    Snappy.GetUncompressedLength.X86_64.validSubregion valid contained
  have first := Snappy.GetUncompressedLength.X86_64.containsTrans contained
    (containsOffset wordValid (offset := i) (width := 1) (by change i + 1 ≤ 8; omega) (by decide))
  have second := stack_access entry (offset := offset+j) (width := 1) (by omega) (by decide)
  rw [slot_add] at same
  exact distinctAddresses apart second (same ▸ first)

def storeStack (place : Placement) (memory : Mem) (writes : List (Nat × Val)) : Mem :=
  writes.foldl (fun m row => m.writeSize .q (place.slot row.1) row.2) memory

theorem stack_store_outside {s : Invocation} (entry : Entry s) {memory : Mem} {writes : List (Nat × Val)}
    (bounded : ∀ row ∈ writes, row.1 + 8 ≤ 56) {address : Val}
    (outside : ¬s.place.stack.contains address 1) :
    (storeStack s.place memory writes).read address = memory.read address := by
  induction writes generalizing memory with
  | nil => rfl
  | cons head tail ih =>
    change (storeStack s.place (memory.writeSize .q (s.place.slot head.1) head.2) tail).read address = _
    rw [ih (by intro row member; exact bounded row (List.mem_cons_of_mem _ member))]
    apply readAfterStore
    intro byte within equal
    change byte < 8 at within
    have fits := bounded head List.mem_cons_self
    have stack := stack_access entry (offset := head.1+byte) (width := 1) (by omega) (by decide)
    rw [← slot_add] at stack
    exact outside (equal.symm ▸ stack)

theorem image_after_stack {s : Invocation} (entry : Entry s) {memory : Mem} {writes : List (Nat × Val)}
    (bounded : ∀ row ∈ writes, row.1 + 8 ≤ 56) {r : Region} (valid : r.valid) (apart : s.place.stack.disjoint r)
    (location width : Nat) (inside : location + width ≤ r.size) :
    Site.bytesAt (storeStack s.place memory writes) (r.base + BitVec.ofNat 64 location) width =
      Site.bytesAt memory (r.base + BitVec.ofNat 64 location) width := by
  unfold Site.bytesAt
  apply List.map_congr_left
  intro byte position
  have range := List.mem_range.mp position
  congr 1
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply stack_store_outside entry bounded
  intro overlap
  exact distinctAddresses apart overlap (containsOffset valid (by omega) (by decide))

end Snappy.Uncompress.X86_64
