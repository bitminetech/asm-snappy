import SnappyProofs.CompressBlock.ARM64WriteLiteral

namespace Snappy.CompressBlock.ARM64

open Arm64

def pendingLiteral (s : State) : List UInt8 :=
  referenceLiteral (spanBytes s.mem (s.readReg64 .x3) (s.readReg64 .x4).toNat).toByteArray
    (s.readReg64 .x9).toNat (s.readReg64 .x10).toNat

/-- The match edge emits the pending literal when the search advanced
past its start. An immediate re-match reaches the same encoding state
without emitting a literal. -/
theorem write_pending_literal {base : Addr} {s : State} {capacity : Nat}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : (s.pc = base + 172#64 ∧ (s.readReg64 .x9).toNat < (s.readReg64 .x10).toNat) ∨
      (s.pc = base + 288#64 ∧ s.readReg64 .x9 = s.readReg64 .x10))
    (within : (s.readReg64 .x10).toNat ≤ (s.readReg64 .x4).toNat)
    (bound : (s.readReg64 .x4).toNat ≤ 65536)
    (readable : ∀ i width, i + width ≤ (s.readReg64 .x4).toNat →
      s.mem.canRead (s.readReg64 .x3 + BitVec.ofNat 64 i) width = true)
    (output : OutputExtent base s.mem (s.readReg64 .x5) capacity)
    (room : (s.readReg64 .x10).toNat - (s.readReg64 .x9).toNat + 3 ≤ capacity)
    (separate : ∀ i < (s.readReg64 .x4).toNat, ∀ j < capacity,
      s.readReg64 .x3 + BitVec.ofNat 64 i ≠ s.readReg64 .x5 + BitVec.ofNat 64 j) :
    ∃ t, EmitWithin base s t (15 + 6 * ((s.readReg64 .x10).toNat - (s.readReg64 .x9).toNat)) ∧ t.pc = base + 288#64 ∧ t.status = .Running ∧
      WriteSpan s.mem t.mem (s.readReg64 .x5) (pendingLiteral s) ∧
      t.readReg64 .x5 = s.readReg64 .x5 + BitVec.ofNat 64 (pendingLiteral s).length ∧
      (pendingLiteral s).length ≤ (s.readReg64 .x10).toNat - (s.readReg64 .x9).toNat + 3 := by
  rcases pc with ⟨before, nonempty⟩ | ⟨ready, empty⟩
  · obtain ⟨t, progress, live, finish, literal, cursor, bytes⟩ :=
      write_literal .beforeMatch loaded running before nonempty within bound readable output room separate
    exact ⟨t, progress, finish, live, literal, cursor, bytes⟩
  · have none : pendingLiteral s = [] := by
      unfold pendingLiteral
      rw [empty, referenceLiteral.empty]
    rw [none]
    exact ⟨s, ⟨0, .refl _, Nat.zero_le _⟩, ready, running, WriteSpan.nil _ _, (BitVec.add_zero _).symm, by simp⟩

end Snappy.CompressBlock.ARM64
