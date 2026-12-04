import SnappyProofs.FrameUncompress.ARM64Expected
import SnappyProofs.FrameUncompress.ARM64EntryPrefix
import SnappyProofs.UncompressBlock.ARM64Permissions

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.UncompressBlock.ARM64 (stable_bytes)

def slice (outer : Region) (offset width : Nat) : Region :=
  ⟨outer.base + BitVec.ofNat 64 offset, width⟩

theorem sliceAddress {outer : Region} (ending : EndRepresentable outer) {offset : Nat}
    (fits : offset ≤ outer.size) :
    (outer.base + BitVec.ofNat 64 offset).toNat = outer.base.toNat + offset := by
  change outer.base.toNat + outer.size < 2 ^ 64 at ending
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem sliceEnd {outer : Region} (ending : EndRepresentable outer) {offset width : Nat}
    (fits : offset + width ≤ outer.size) : EndRepresentable (slice outer offset width) := by
  change (outer.base + BitVec.ofNat 64 offset).toNat + width < 2 ^ 64
  rw [sliceAddress ending (by omega)]
  change outer.base.toNat + outer.size < 2 ^ 64 at ending
  omega

theorem sliceContains {outer : Region} {offset width : Nat} (ending : EndRepresentable outer)
    (fits : offset + width ≤ outer.size) {a : Addr} {n : Nat}
    (inside : (slice outer offset width).contains ⟨a, n⟩) : outer.contains ⟨a, n⟩ := by
  change (outer.base + BitVec.ofNat 64 offset).toNat ≤ a.toNat ∧
    a.toNat + n ≤ (outer.base + BitVec.ofNat 64 offset).toNat + width at inside
  rw [sliceAddress ending (by omega)] at inside
  change outer.base.toNat ≤ a.toNat ∧ a.toNat + n ≤ outer.base.toNat + outer.size
  omega

theorem sliceSeparate {outer other : Region} (ending : EndRepresentable outer) {offset width : Nat}
    (fits : offset + width ≤ outer.size) (apart : outer.disjoint other) :
    (slice outer offset width).disjoint other := by
  unfold Region.disjoint at apart ⊢
  change width = 0 ∨ other.size = 0 ∨ (outer.base + BitVec.ofNat 64 offset).toNat + width ≤ other.base.toNat ∨
    other.base.toNat + other.size ≤ (outer.base + BitVec.ofNat 64 offset).toNat
  rw [sliceAddress ending (by omega)]
  rcases apart with empty | empty | left | right
  · exact .inl (by omega)
  · exact .inr (.inl empty)
  · exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr (by omega)))

theorem separateSymmetric {left right : Region} (h : left.disjoint right) : right.disjoint left := by
  unfold Region.disjoint at *
  rcases h with a | b | c | d
  · exact .inr (.inl a)
  · exact .inl b
  · exact .inr (.inr (.inr c))
  · exact .inr (.inr (.inl d))

structure MemoryFrame (s : Invocation) (memory : Memory) : Prop where
  cells : ∀ a, ¬MutableByte s a → memory.cells a = s.cpu.mem.cells a
  permissions : ∀ a, memory.perm a = s.cpu.mem.perm a
  readable : ∀ a n, s.cpu.mem.canRead a n = true → memory.canRead a n = true

theorem MemoryFrame.canWrite {s : Invocation} {m : Memory} (frame : MemoryFrame s m)
    (a : Addr) (width : Nat) : m.canWrite a width = s.cpu.mem.canWrite a width :=
  allPerm_eq frame.permissions _ _ _

theorem MemoryFrame.readGrant {s : Invocation} {m : Memory} {region : Region}
    (frame : MemoryFrame s m) (entry : Entry s) (allowed : region ∈ borrowedRegions s ++ [frameRegion s, outputRegion s]) :
    ReadGrant m region := by
  intro a n positive contained
  exact frame.readable a n (entry.read _ allowed a n positive contained)

theorem MemoryFrame.writeGrant {s : Invocation} {m : Memory} {region : Region}
    (frame : MemoryFrame s m) (entry : Entry s) (allowed : region ∈ mutableRegions s) :
    WriteGrant m region := by
  intro a n positive contained
  rw [frame.canWrite]
  exact entry.write _ allowed a n positive contained

theorem MemoryFrame.borrowed {s : Invocation} {m : Memory} {region : Region}
    (frame : MemoryFrame s m) (entry : Entry s) (belongs : region ∈ borrowedRegions s)
    {a : Addr} (inside : region.contains ⟨a, 1⟩) : m.cells a = s.cpu.mem.cells a := by
  apply frame.cells
  rintro ⟨target, mutable, overlaps⟩
  exact regionPointDisjoint (entry.writesSeparate target mutable region (List.mem_append_right _ belongs)) overlaps inside

end Snappy.FrameUncompress.ARM64
