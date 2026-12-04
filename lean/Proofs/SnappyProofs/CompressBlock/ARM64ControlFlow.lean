import SnappyProofs.CompressBlock.ARM64Liveness
import SnappyProofs.CompressBlock.ARM64Observations

namespace Snappy.CompressBlock.ARM64

open Arm64

private def displacementAligned : Instr → Bool
  | .b off | .bCond _ off | .cbz _ _ _ off => decide (off.toNat % 4 = 0)
  | _ => true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem image_branch_alignment : ∀ i : Fin Image.arm64Words.length,
    (decode Image.arm64Words[i]).any displacementAligned = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem after_prologue_edges : ∀ i : Fin Image.arm64Words.length,
    (if i.val < 2 then true
     else (decode Image.arm64Words[i]).any
       (fun op => (successors i.val op).all fun j => decide (2 ≤ j))) = true := by
  decide +kernel

private theorem next_word (base : Addr) (i : Nat) :
    base + BitVec.ofNat 64 (4 * i) + 4#64 = base + BitVec.ofNat 64 (4 * (i + 1)) := by
  change base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 4 = _
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_succ]

private theorem relative_branch (base : Addr) (i : Nat) (off : Addr)
    (aligned : off.toNat % 4 = 0) :
    base + BitVec.ofNat 64 (4 * i) + off = base + BitVec.ofNat 64 (4 * branchIndex i off) := by
  let rel := BitVec.ofNat 64 (4 * i) + off
  have multiple : rel.toNat % 4 = 0 := by
    dsimp [rel]
    change (((4 * i) % 2 ^ 64 + off.toNat) % 2 ^ 64) % 4 = 0
    omega
  have exactOffset : 4 * (rel.toNat / 4) = rel.toNat := by omega
  unfold branchIndex
  change base + BitVec.ofNat 64 (4 * i) + off = base + BitVec.ofNat 64 (4 * (rel.toNat / 4))
  rw [BitVec.add_assoc, exactOffset, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Every non-returning linked retirement reaches one of its decoded
successor sites, including the exact signed branch offset. -/
theorem Retirement.successor {base : Addr} {s t : State} {op : Instr}
    (retired : Retirement base op s t) (nonret : ∀ r, op ≠ .ret r) :
    ∃ j ∈ successors retired.index.val op, t.pc = base + BitVec.ofNat 64 (4 * j) := by
  have aligns := image_branch_alignment retired.index
  rw [retired.opcode] at aligns
  change displacementAligned op = true at aligns
  have fallthrough : s.pc + 4#64 = base + BitVec.ofNat 64 (4 * (retired.index.val + 1)) :=
    (congrArg (fun pc => pc + 4#64) retired.pc).trans (next_word base retired.index.val)
  have taken (off : Addr) (ok : off.toNat % 4 = 0) :
      s.pc + off = base + BitVec.ofNat 64 (4 * branchIndex retired.index.val off) :=
    (congrArg (fun pc => pc + off) retired.pc).trans (relative_branch base retired.index.val off ok)
  rw [retired.nextPC]
  cases op <;> simp only [Snappy.CompressBlock.ARM64.nextPC, successors] <;>
    try exact ⟨retired.index.val + 1, by simp, fallthrough⟩
  case b offset =>
    exact ⟨branchIndex retired.index.val offset, by simp, taken offset (of_decide_eq_true aligns)⟩
  case bCond cond offset =>
    by_cases yes : ConditionHolds cond s.pstate = true
    · rw [ite_eq_left yes]
      exact ⟨branchIndex retired.index.val offset, by simp, taken offset (of_decide_eq_true aligns)⟩
    · rw [ite_eq_right yes]
      exact ⟨retired.index.val + 1, by simp, fallthrough⟩
  case cbz w nonzero rt offset =>
    by_cases yes : (if nonzero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) = true
    · rw [ite_eq_left yes]
      exact ⟨branchIndex retired.index.val offset, by simp, taken offset (of_decide_eq_true aligns)⟩
    · rw [ite_eq_right yes]
      exact ⟨retired.index.val + 1, by simp, fallthrough⟩
  case ret r => exact (nonret r rfl).elim

theorem Retirement.nextFiniteSite {base : Addr} {s t : State} {op : Instr}
    (retired : Retirement base op s t) (nonret : ∀ r, op ≠ .ret r) :
    ∃ j : Fin Image.arm64Words.length, j.val ∈ successors retired.index.val op ∧
      t.pc = base + BitVec.ofNat 64 (4 * j.val) := by
  obtain ⟨j, allowed, pc⟩ := retired.successor nonret
  have table := (site_liveness retired.opcode).1
  rw [List.all_eq_true] at table
  exact ⟨⟨j, of_decide_eq_true (table j allowed)⟩, allowed, pc⟩

/-- Once past the descriptor loads, a non-returning instruction
cannot re-enter them. -/
theorem Retirement.staysAfterPrologue {base : Addr} {s m t : State} {op next : Instr}
    (first : Retirement base op s m) (continuation : Retirement base next m t)
    (nonret : ∀ r, op ≠ .ret r) (after : 2 ≤ first.index.val) :
    2 ≤ continuation.index.val := by
  obtain ⟨j, allowed, pc⟩ := first.nextFiniteSite nonret
  have edges := after_prologue_edges first.index
  rw [ite_eq_right (Nat.not_lt_of_ge after), first.opcode] at edges
  change (successors first.index.val op).all (fun j => decide (2 ≤ j)) = true at edges
  rw [List.all_eq_true] at edges
  have site := linked_site_unique base continuation.index j (continuation.pc.symm.trans pc)
  rw [site]
  exact of_decide_eq_true (edges j.val allowed)

end Snappy.CompressBlock.ARM64
