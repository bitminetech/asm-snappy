import SnappyProofs.Uncompress.X86_64Postcondition

namespace Snappy.Uncompress.X86_64

open X86

theorem outcome_matches {left right lf rf : Invocation} {ln rn : Nat} {lt rt}
    (same : ProtectedEq left right)
    (lrun : Runs left lf ln lt) (rrun : Runs right rf rn rt)
    (lref : ReferenceAt left lf.cpu) (rref : ReferenceAt right rf.cpu) :
    OutcomeEq lf rf := by
  have oracle : specification left = specification right := by
    unfold specification
    rw [same.bytes, same.publicFields.capacity]
  have link : lf.cpu.rip = rf.cpu.rip :=
    lrun.2.2.2.1.trans (same.publicFields.link.trans rrun.2.2.2.1.symm)
  unfold ReferenceAt at lref rref
  rw [← oracle] at rref
  cases verdict : specification left with
  | error status =>
    rw [verdict] at lref rref
    refine ⟨lref.2.trans rref.2.symm, link, ?_⟩
    intro accepted
    have refused : (BitVec.ofNat 64 status.status : Val) ≠ 0#64 := by cases status <;> decide +kernel
    exact False.elim (refused (lref.2.symm.trans accepted))
  | ok payload =>
    rw [verdict] at lref rref
    refine ⟨lref.2.1.trans rref.2.1.symm, link, ?_⟩
    intro _
    rw [lrun.1, rrun.1]
    refine ⟨same.publicFields.output, lref.2.2.1.trans rref.2.2.1.symm,
      lref.2.2.2.1.trans rref.2.2.2.1.symm, ?_⟩
    intro i within
    rw [lref.2.2.2.1, BitVec.toNat_ofNat] at within
    have fits := Nat.lt_of_lt_of_le within (Nat.mod_le _ _)
    exact (lref.2.2.2.2 i fits).trans (rref.2.2.2.2 i fits).symm

end Snappy.Uncompress.X86_64
