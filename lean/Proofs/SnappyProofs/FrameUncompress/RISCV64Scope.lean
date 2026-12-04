import SnappyProofs.FrameUncompress.RISCV64StackRows
import SnappyProofs.Uncompress.RISCV64DecoderEntry

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Region separatedPoint containsOffset)
open Snappy.Uncompress.RISCV64 (containedRegionValid disjointEnclosed)

theorem borrowedCells {start : Invocation} (entry : Entry start) (before : Cursor start)
    {r : Region} (borrowed : r ∈ start.place.executable ++ start.place.borrowed) {a : Addr}
    (inside : r.contains a 1) : before.memory.cells a = start.memory.cells a := by
  apply before.cells
  rintro ⟨other, member, atOther⟩
  exact separatedPoint (entry.writeSeparate other member r borrowed) atOther inside

theorem rangeContained {outer : Region} (_valid : outer.valid) {offset length : Nat}
    (fits : offset + length ≤ outer.size) (strict : outer.base.toNat + outer.size < 2^64) :
    outer.contains (outer.base + BitVec.ofNat 64 offset) length := by
  have integer : (outer.base + BitVec.ofNat 64 offset).toNat = outer.base.toNat + offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64),
      Nat.mod_eq_of_lt (by omega : outer.base.toNat + offset < 2^64)]
  change outer.base.toNat ≤ _ ∧ _ + length ≤ outer.base.toNat + outer.size
  rw [integer]
  omega

theorem payloadContained {start : Invocation} (entry : Entry start) {offset length : Nat}
    (fits : offset + length ≤ start.place.bytes.size) :
    start.place.encoded.contains (start.place.data + BitVec.ofNat 64 offset) length := by
  have borrowed : start.place.encoded ∈ start.place.borrowed := by simp [Placement.borrowed]
  exact rangeContained (entry.mapped _ (List.mem_append_left _ (List.mem_append_right _ borrowed)))
    fits entry.dataEnd

theorem outputContained {start : Invocation} (entry : Entry start) {offset length : Nat}
    (fits : offset + length ≤ start.place.outputBytes.size) :
    start.place.outputBytes.contains (start.place.output + BitVec.ofNat 64 offset) length :=
  rangeContained (entryMutable entry (by simp [Placement.mutable])) fits entry.outputEnd

theorem stackContained {start : Invocation} (entry : Entry start) {offset length : Nat}
    (fits : offset + length ≤ 128) :
    start.place.frame.contains (start.place.stack + BitVec.ofNat 64 offset) length :=
  rangeContained (entryMutable entry (by simp [Placement.mutable])) fits entry.frameEnd

theorem frameSeparateBorrowed {start : Invocation} (entry : Entry start) {addr : Addr} {n : Nat}
    (inside : start.place.frame.contains addr n) {r : Region}
    (borrowed : r ∈ start.place.executable ++ start.place.borrowed) :
    (⟨addr, n⟩ : Region).disjoint r :=
  disjointEnclosed inside (entry.writeSeparate _ (by simp [Placement.mutable]) _ borrowed)

theorem slotWordNext (p : Placement) (i : Fin 16) (bound : i.val + 1 < 16) :
    stackSlot p i + 8#64 = stackSlot p ⟨i.val + 1, bound⟩ := by
  unfold stackSlot
  simp only [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]

theorem slotPairWord (p : Placement) (memory : Memory) (i j : Fin 16) (word : Addr) :
    (memory.write64 (stackSlot p j) word).read64 (stackSlot p i) =
      if i = j then word else memory.read64 (stackSlot p i) := by
  unfold stackSlot
  rw [write64_read64_slot memory p.stack word (8 * i.val) (8 * j.val)
    (by have := i.isLt; omega) (by have := j.isLt; omega) (by omega) (by omega)]
  by_cases same : i = j
  · subst j
    simp
  · have off : 8 * i.val ≠ 8 * j.val := by
      intro offset
      apply same
      exact Fin.ext (by omega)
    rw [ite_eq_right same, ite_eq_right off]

end Snappy.FrameUncompress.RISCV64
