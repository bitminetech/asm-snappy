import SnappyProofs.Uncompress.RISCV64Publish

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat scanPerm)

theorem publicationFrame {start : Invocation} (entry : Entry start) {memory : Memory} {n : Nat}
    (fit : 24 + n ≤ start.place.capacity) (saved : FrameSaved start memory) :
    FrameSaved start (publishedMemory start.place memory n) := by
  have cap := Nat.le_max_left start.place.capacity 8
  have apart := entry.stackSeparate start.place.outputRegion (by simp)
  intro i small
  have apartWord (off : Nat) (bound : off + 8 ≤ 24) {a b : Nat} (ha : a < 8) (hb : b < 8) :
      start.place.stackAt (8 * i) + BitVec.ofNat 64 a ≠
        start.place.output + BitVec.ofNat 64 off + BitVec.ofNat 64 b := by
    have stack := stackWithin entry (offset := 8 * i + a) (width := 1) (by omega) (by decide)
    rw [← stackAt_add] at stack
    have out := containsOffset entry.outputValid (offset := off + b) (width := 1)
      (by change off + b + 1 ≤ max start.place.capacity 8; omega) (by decide)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at out
    intro same
    exact separatedPoint apart stack (same.symm ▸ out)
  unfold publishedMemory
  rw [write64_read64_outside _ _ _ _ (fun _ hi _ hj => apartWord 16 (by decide) hi hj),
    write64_read64_outside _ _ _ _ (fun _ hi _ hj => apartWord 8 (by decide) hi hj)]
  exact saved i small

theorem publicationWords (p : Placement) (memory : Memory) (n : Nat) :
    (publishedMemory p memory n).read64 (p.output + 8#64) = 24#64 ∧
    (publishedMemory p memory n).read64 (p.output + 16#64) = BitVec.ofNat 64 n := by
  unfold publishedMemory
  refine ⟨?_, write64_read64_same _ _ _⟩
  rw [write64_read64_slot _ p.output _ 8 16 (by decide) (by decide) (by decide) (by decide)]
  exact write64_read64_same _ _ _

theorem publishedCapacity (p : Placement) (memory : Memory) (n : Nat) :
    (publishedMemory p memory n).read64 p.output = memory.read64 p.output := by
  unfold publishedMemory
  have address : p.output + BitVec.ofNat 64 0 = p.output := BitVec.add_zero _
  -- The two stores target the adjacent non-capacity words.
  simpa only [address, ite_eq_right (by decide : (0 : Nat) ≠ 16), ite_eq_right (by decide : (0 : Nat) ≠ 8)] using ((write64_read64_slot (memory.write64 (p.output + 8#64) 24#64)
    p.output (BitVec.ofNat 64 n) 0 16 (by decide) (by decide) (by decide) (by decide)).trans
      (write64_read64_slot memory p.output 24#64 0 8 (by decide) (by decide) (by decide) (by decide)))

theorem outMapped {start : Invocation} (entry : Entry start) (cursor : Cursor start) {i : Nat}
    (inside : i < start.place.outputRegion.size) :
    (cursor.memory.perm (start.place.output + BitVec.ofNat 64 i)).isSome = true := by
  have read : cursor.memory.canRead start.place.output start.place.outputRegion.size = true :=
    cursor.permissions.1 _ _ entry.outputRead
  have mapped := mapped_of_read cursor.memory start.place.output _ read
  rw [show start.place.outputRegion.size = i + (1 + (start.place.outputRegion.size - (i + 1))) by omega] at mapped
  have one := scanPerm (check := (·.isSome)) i 1 (start.place.outputRegion.size - (i + 1)) mapped
  simpa [Arm64.Memory.allPerm] using one

theorem publishedBytes {start : Invocation} (entry : Entry start) (before after : Cursor start) {n : Nat}
    (fit : 24 + n ≤ start.place.capacity) (memory : after.memory = publishedMemory start.place before.memory n)
    {bytes : ByteArray} (size : bytes.size = n)
    (payload : Block.RawOutput ⟨before.machine, before.cpu, before.memory⟩ (start.place.destination n).base bytes) :
    Block.RawOutput ⟨after.machine, after.cpu, after.memory⟩ (start.place.destination n).base bytes := by
  have cap := Nat.le_max_left start.place.capacity 8
  intro i small
  have atByte : Snappy.UncompressBlock.RISCV64.addressAt (start.place.destination n).base i =
      start.place.output + BitVec.ofNat 64 (24 + i) := by
    unfold Snappy.UncompressBlock.RISCV64.addressAt Placement.destination
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have holds : 24 + i < start.place.outputRegion.size := by
    change 24 + i < max start.place.capacity 8
    omega
  have sameCell : after.memory.cells (start.place.output + BitVec.ofNat 64 (24 + i)) =
      before.memory.cells (start.place.output + BitVec.ofNat 64 (24 + i)) := by
    rw [memory]
    unfold publishedMemory
    have noOverlap (d : Nat) (whereWord : d = 8 ∨ d = 16) (j : Nat) (under : j < 8) :
        start.place.output + BitVec.ofNat 64 (24 + i) ≠
          start.place.output + BitVec.ofNat 64 d + BitVec.ofNat 64 j := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      intro bad
      have collision := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp bad)
      have endpoint := entry.outputEnd
      change start.place.output.toNat + max start.place.capacity 8 < 2 ^ 64 at endpoint
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 24 + i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : d + j < 2 ^ 64)] at collision
      omega
    rw [write64_cells_outside _ _ _ _ (noOverlap 16 (.inr rfl)), write64_cells_outside _ _ _ _ (noOverlap 8 (.inl rfl))]
  have raw := payload i small
  change before.machine.mem.get? (Snappy.UncompressBlock.RISCV64.addressAt (start.place.destination n).base i).toNat = _ at raw
  change after.machine.mem.get? (Snappy.UncompressBlock.RISCV64.addressAt (start.place.destination n).base i).toNat = _
  rw [atByte] at raw ⊢
  rw [before.ram _ (outMapped entry before holds)] at raw
  rw [after.ram _ (outMapped entry after holds)]
  simpa only [Arm64.Memory.read8, sameCell] using raw

end Snappy.Uncompress.RISCV64
