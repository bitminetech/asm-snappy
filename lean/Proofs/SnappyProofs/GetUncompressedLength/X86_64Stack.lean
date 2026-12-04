import SnappyProofs.Crc32c.X86_64Memory
import SnappyProofs.GetUncompressedLength.X86_64Expected
import SnappyProofs.GetUncompressedLength.X86_64
import SnappyProofs.ReadLength.X86_64Memory

namespace Snappy.GetUncompressedLength.X86_64

open X86
open Snappy.ReadLength.X86_64 (Region containsOffset distinctAddresses offsetNat readAfterStore)

theorem frameValid {start : Invocation} (entry : Entry start) : start.place.stack.valid :=
  entry.valid _ (by simp)

theorem stackAccess {start : Invocation} (entry : Entry start) {offset width : Nat}
    (fits : offset + width ≤ 56) (nonempty : 0 < width) :
    start.place.stack.contains (start.place.stackAt offset) width := by
  apply containsOffset (frameValid entry) _ nonempty
  simpa [entry.stackSize] using fits

theorem stackAtNat {start : Invocation} (entry : Entry start) {offset : Nat} (within : offset < 56) :
    (start.place.stackAt offset).toNat = start.place.stack.base.toNat + offset := by
  exact offsetNat (frameValid entry) (by rwa [entry.stackSize])

theorem stackAt_add (p : Placement) (left right : Nat) :
    p.stackAt left + BitVec.ofNat 64 right = p.stackAt (left + right) := by
  simp [Placement.stackAt, BitVec.add_assoc, BitVec.ofNat_add]

theorem containsTrans {outer inner : Region} {address : Val} {width : Nat}
    (enclosed : outer.contains inner.base inner.size) (inside : inner.contains address width) :
    outer.contains address width := by
  unfold Region.contains at enclosed inside ⊢
  omega

theorem validSubregion {outer inner : Region} (large : outer.valid)
    (contained : outer.contains inner.base inner.size) : inner.valid := by
  obtain ⟨left, right⟩ := contained
  refine ⟨by have bound := large.1; omega, ?_⟩
  intro offset within
  let rel := inner.base.toNat - outer.base.toNat + offset
  have existsInside : rel < outer.size := by dsimp [rel]; omega
  have address : inner.base + BitVec.ofNat 64 offset = outer.base + BitVec.ofNat 64 rel := by
    apply BitVec.eq_of_toNat_eq
    have upper : inner.base.toNat + offset < 2 ^ 64 := by have bound := large.1; omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
      Nat.mod_eq_of_lt upper, offsetNat large existsInside]
    dsimp [rel]
    omega
  rw [address]
  exact large.2 rel existsInside

theorem disjointSubregions {outer inner other : Region}
    (contained : outer.contains inner.base inner.size) (disjoint : outer.disjoint other) : inner.disjoint other := by
  unfold Region.contains at contained
  unfold Region.disjoint at disjoint ⊢
  rcases disjoint with a | b | c | d
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

theorem disjointSymm {a b : Region} (separate : a.disjoint b) : b.disjoint a := by
  unfold Region.disjoint at separate ⊢
  rcases separate with a | b | before | after
  · exact Or.inr (Or.inl a)
  · exact Or.inl b
  · exact Or.inr (Or.inr (Or.inr before))
  · exact Or.inr (Or.inr (Or.inl after))

theorem wordOutsideStack {start : Invocation} (entry : Entry start) {other : Region} {address : Val}
    (valid : other.valid) (other8 : other.contains address 8) (apart : start.place.stack.disjoint other)
    {offset : Nat} (within : offset + 8 ≤ 56) : WordDisjoint address (start.place.stackAt offset) := by
  intro i hi j hj same
  have wordValid : (⟨address, 8⟩ : Region).valid := validSubregion valid other8
  have source := containsTrans other8 (containsOffset wordValid (offset := i) (width := 1)
    (by change i + 1 ≤ 8; omega) (by decide))
  have target := stackAccess entry (offset := offset+j) (width := 1) (by omega) (by decide)
  rw [stackAt_add] at same
  exact distinctAddresses apart target (same ▸ source)

def storeStack (p : Placement) (memory : Mem) (writes : List (Nat × Val)) : Mem :=
  writes.foldl (fun m row => m.writeSize .q (p.stackAt row.1) row.2) memory

theorem storeStack_append (p : Placement) (memory : Mem) (a b : List (Nat × Val)) :
    storeStack p memory (a ++ b) = storeStack p (storeStack p memory a) b := by
  simp [storeStack, List.foldl_append]

theorem storedOutside {start : Invocation} (entry : Entry start) {writes : List (Nat × Val)}
    (bounded : ∀ row ∈ writes, row.1 + 8 ≤ 56) (memory : Mem) {address : Val}
    (exclusive : ¬start.place.stack.contains address 1) :
    (storeStack start.place memory writes).read address = memory.read address := by
  induction writes generalizing memory with
  | nil => rfl
  | cons head rest ih =>
    change (storeStack start.place (memory.writeSize .q (start.place.stackAt head.1) head.2) rest).read address = _
    rw [ih (by intro row item; exact bounded row (List.mem_cons_of_mem _ item))]
    apply readAfterStore
    intro byte within same
    change byte < 8 at within
    have fits := bounded head (List.mem_cons_self)
    have inside := stackAccess entry (offset := head.1 + byte) (width := 1) (by omega) (by decide)
    rw [← stackAt_add] at inside
    exact exclusive (same.symm ▸ inside)

theorem readWordOfBytes {left right : Mem} {address : Val}
    (equal : ∀ byte < 8, left.read (address + BitVec.ofNat 64 byte) = right.read (address + BitVec.ofNat 64 byte)) :
    left.readSize .q address = right.readSize .q address := by
  apply Mem.readN_congr
  exact equal

theorem readOtherWord (memory : Mem) {reader writer value : Val} (apart : WordDisjoint reader writer) :
    (memory.writeSize .q writer value).readSize .q reader = memory.readSize .q reader :=
  readWordOfBytes fun i within => readAfterStore _ _ _ _ _ (apart i within)

private theorem readWordBits (m : Mem) : ∀ (n : Nat) (a value : Val),
    (∀ k < n, m.read (a + BitVec.ofNat 64 k) = (value >>> (8 * k)).setWidth 8) →
    ∀ i, (m.readN a n).getLsbD i = (decide (i < 8 * n) && value.getLsbD i)
  | 0, _, _, _, _ => by simp [Mem.readN]
  | n + 1, a, value, bytes, i => by
    have first := bytes 0 (by omega)
    simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero] at first
    have rest := readWordBits m n (a + 1) (value >>> 8) (fun k hk => by
      rw [show a + 1 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) by bv_omega,
        bytes (k + 1) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega)
    show (((m.readN (a + 1) n) <<< 8) ||| (m.read a).setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, first, BitVec.getLsbD_setWidth]
    by_cases small : i < 8
    · simp [small, show i < 64 by omega, show i < 8 * (n + 1) by omega]
    · rw [rest (i - 8), BitVec.getLsbD_ushiftRight, show 8 + (i - 8) = i by omega]
      by_cases bit : i < 64
      · simp [small, bit, show (i - 8 < 8 * n) ↔ i < 8 * (n + 1) by omega]
      · simp [small, bit, BitVec.getLsbD_of_ge value i (by omega)]

theorem readSize_writeSize_q (m : Mem) (a value : Val) : (m.writeSize .q a value).readSize .q a = value := by
  change (m.writeN a value 8).readN a 8 = value
  apply BitVec.eq_of_getLsbD_eq
  intro i within
  rw [readWordBits _ 8 a value (fun k hk => Snappy.Crc32c.X86_64.write_inside m a value 8 k hk (by decide)) i]
  simp [show i < 8 * 8 by omega]

end Snappy.GetUncompressedLength.X86_64
