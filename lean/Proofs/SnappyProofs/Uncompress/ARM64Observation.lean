import SnappyProofs.Uncompress.ARM64Expected

namespace Snappy.Uncompress.ARM64

open Arm64

theorem same_reference_result {a b af bf : Invocation} (protectedState : ProtectedEq a b)
    (runA : Runs a af an aTrace) (runB : Runs b bf bn bTrace)
    (left : ReferenceAt a af.cpu) (right : ReferenceAt b bf.cpu) :
    OutcomeEq af bf := by
  have referenceEq : SnappyReference.uncompress a.bytes a.capacity = SnappyReference.uncompress b.bytes b.capacity := by
    rw [protectedState.encoded, protectedState.view.capacity]
  have returnAddr : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr := by
    simp [State.readReg64, protectedState.view.registers]
  have addresses : af.outputBase = bf.outputBase := by
    have lo := congrArg Invocation.outputBase runA.1
    have hi := congrArg Invocation.outputBase runB.1
    exact lo.trans (protectedState.view.output.trans hi.symm)
  have runOutA : af.outputBase = a.outputBase := by
    have eq := congrArg Invocation.outputBase runA.1
    exact eq
  have runOutB : bf.outputBase = b.outputBase := by
    have eq := congrArg Invocation.outputBase runB.1
    exact eq
  have pc := runA.2.2.1.trans (returnAddr.trans runB.2.2.1.symm)
  unfold ReferenceAt at left right
  rw [← referenceEq] at right
  cases result : SnappyReference.uncompress a.bytes a.capacity with
  | error status =>
    rw [result] at left right
    refine ⟨left.2.trans right.2.symm, pc, ?_⟩
    intro ok
    have impossible : (BitVec.ofNat 64 status.status : Addr) ≠ 0#64 := by cases status <;> decide +kernel
    exact False.elim (impossible (left.2.symm.trans ok))
  | ok bytes =>
    rw [result] at left right
    refine ⟨left.2.1.trans right.2.1.symm, pc, ?_⟩
    intro _
    rw [runOutA, runOutB]
    refine ⟨protectedState.view.output, left.2.2.1.trans right.2.2.1.symm,
      left.2.2.2.1.trans right.2.2.2.1.symm, ?_⟩
    intro index within
    rw [left.2.2.2.1, BitVec.toNat_ofNat] at within
    have small : index < bytes.size := Nat.lt_of_lt_of_le within (Nat.mod_le _ _)
    rw [BitVec.add_assoc, BitVec.add_assoc]
    have aByte := left.2.2.2.2 index small
    have bByte := right.2.2.2.2 index small
    rw [BitVec.add_assoc] at aByte bByte
    exact aByte.trans bByte.symm

end Snappy.Uncompress.ARM64
