import SnappyProofs.Compress.X86_64Entry

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Extent)

def slice (parent : Extent) (offset size : Nat) : Extent :=
  ⟨parent.base + BitVec.ofNat 64 offset, size⟩

theorem slice_contains {parent : Extent} {offset size : Nat} {address : Val}
    (within : offset + size ≤ parent.width) (hit : (slice parent offset size).contains address) :
    parent.contains address := by
  obtain ⟨i, hi, rfl⟩ := hit
  refine ⟨offset + i, by change i < size at hi; omega, ?_⟩
  simp only [slice, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem slice_user {parent : Extent} {offset size : Nat}
    (within : offset + size ≤ parent.width) (user : parent.base.toNat + parent.width ≤ 2 ^ 47) :
    (slice parent offset size).base.toNat + (slice parent offset size).width ≤ 2 ^ 47 := by
  change (parent.base + BitVec.ofNat 64 offset).toNat + size ≤ 2 ^ 47
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : parent.base.toNat + offset < 2 ^ 64)]
  omega

theorem slice_disjoint {parent : Extent} {start len next width : Nat}
    (within : next + width ≤ parent.width) (user : parent.base.toNat + parent.width ≤ 2 ^ 47)
    (apart : start + len ≤ next) : (slice parent start len).separate (slice parent next width) := by
  intro a x y
  obtain ⟨i, hi, left⟩ := x
  obtain ⟨j, hj, right⟩ := y
  have h₁ : i < len := hi
  have h₂ : j < width := hj
  change a = parent.base + BitVec.ofNat 64 start + BitVec.ofNat 64 i at left
  change a = parent.base + BitVec.ofNat 64 next + BitVec.ofNat 64 j at right
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at left right
  have eq := (BitVec.add_right_inj parent.base).mp (left.symm.trans right)
  have numbers := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start + i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : next + j < 2 ^ 64)] at numbers
  omega

theorem slice_outside {parent other : Extent} {offset size : Nat}
    (within : offset + size ≤ parent.width) (separate : parent.separate other) :
    (slice parent offset size).separate other :=
  fun a here => separate a (slice_contains within here)

theorem slice_pair_outside {parent other : Extent} {offset size start length : Nat}
    (within : offset + size ≤ parent.width) (otherWithin : start + length ≤ other.width)
    (separate : parent.separate other) : (slice parent offset size).separate (slice other start length) :=
  fun a here there => separate a (slice_contains within here) (slice_contains otherWithin there)

theorem workspace_width {s : Invocation} (capacity : 32776 ≤ s.place.scratchCapacity) :
    s.place.workspace = ⟨s.place.scratch, s.place.scratchCapacity⟩ := by
  simp [Placement.workspace, Nat.max_eq_left (by omega : 8 ≤ s.place.scratchCapacity)]

theorem output_width {s : Invocation} (capacity : 24 ≤ s.place.outputCapacity) :
    s.place.output = ⟨s.place.target, s.place.outputCapacity⟩ := by
  simp [Placement.output, Nat.max_eq_left (by omega : 8 ≤ s.place.outputCapacity)]

theorem local_slice {s : Invocation} :
    (slice s.place.stack 64 40).base = s.place.localBase := by
  change s.place.entryStack - 152#64 + 64#64 = s.place.entryStack - 88#64
  bv_omega

theorem Entry.stack_position {s : Invocation} (entry : Entry s) :
    (s.place.entryStack - 96#64).toNat = s.place.entryStack.toNat - 96 := by
  have h : (96#64).toNat ≤ s.place.entryStack.toNat := by change 96 ≤ s.place.entryStack.toNat; have := entry.stackRoom; omega
  rw [BitVec.toNat_sub_of_le h]
  rfl

end Snappy.Compress.X86_64
