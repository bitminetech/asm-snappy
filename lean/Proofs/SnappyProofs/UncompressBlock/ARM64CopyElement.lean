import SnappyProofs.UncompressBlock.ARM64ElementStart
import SnappyProofs.UncompressBlock.ARM64CopyValidate
import SnappyProofs.UncompressBlock.ARM64Corrupt

namespace Snappy.UncompressBlock.ARM64

open Arm64
open EthLib.Networking.Snappy

def CopyResult (initial final : State) (consumed : Nat) (produced : ByteArray)
    (offset length : Nat) : Prop :=
  if 0 < offset ∧ offset ≤ produced.size ∧ produced.size + length ≤ outputSize initial then
    ∃ decoded, copyBytes produced offset length = .ok decoded ∧
      LoopEntry initial final consumed decoded ∧ PermissionsUnchanged initial final
  else
    CorruptResult initial final

/-- A decoded copy follows the exact reference overlap recurrence, or returns
the corruption status before writing a payload byte. -/
theorem replay_copy_body {initial current : State} {consumed : Nat} {produced : ByteArray}
    {offset length : Nat} (entry : CallEntry initial)
    (position : PayloadPosition initial current consumed produced)
    (pc : current.pc = initial.pc + 272#64)
    (decodedOffset : copyOffset current = offset) (decodedLength : copyLength current = length) :
    ∃ final steps trace, MetadataRun initial.pc steps trace [] current final ∧
      steps ≤ 6 * length + 13 ∧ CopyResult initial final consumed produced offset length := by
  obtain ⟨checked, checkedTrace, checkedSteps, checkedPath, checkedBound, result⟩ :=
    replay_copy_validation entry position position.outputStart position.outputEnd pc
  have offsetEq := result.offset.trans decodedOffset
  have lengthEq := result.length.trans decodedLength
  have target := result.target
  rw [decodedOffset, decodedLength] at target
  by_cases fits : 0 < offset ∧ offset ≤ produced.size ∧ produced.size + length ≤ outputSize initial
  · have good : ¬ (offset = 0 ∨ produced.size < offset ∨ outputSize initial < produced.size + length) := by
      omega
    rw [ite_eq_right good] at target
    have remainingWord : checked.regs.regs 9#5 = BitVec.ofNat 64 length := by
      rw [← lengthEq]
      simp [copyLength, BitVec.ofNat_toNat]
    have offsetWord : checked.regs.regs 10#5 = BitVec.ofNat 64 offset := by
      rw [← offsetEq]
      simp [copyOffset, BitVec.ofNat_toNat]
    obtain ⟨final, outputSteps, outputTrace, decoded, ran, bound, atTag, copied, payload⟩ :=
      replay_copy_payload entry result.state fits.1 fits.2.1 fits.2.2 remainingWord offsetWord target
    refine ⟨final, checkedSteps + outputSteps, checkedTrace ++ outputTrace,
      checkedPath.append ran, by omega, ?_⟩
    rw [CopyResult, ite_eq_left fits]
    exact ⟨decoded, copied, payload.toLoopEntry atTag, payload.permissions⟩
  · have bad : offset = 0 ∨ produced.size < offset ∨ outputSize initial < produced.size + length := by omega
    rw [ite_eq_left bad] at target
    obtain ⟨returnTrace, returned⟩ := replay_return_silent false result.state.running
      (loaded_outside_output entry result.state.outside) target
    refine ⟨returnState checked false, checkedSteps + 2, checkedTrace ++ returnTrace,
      checkedPath.append returned, by omega, ?_⟩
    rw [CopyResult, ite_eq_right fits]
    exact ⟨rfl, rfl, result.state.outside, result.state.permissions, result.state.running⟩

end Snappy.UncompressBlock.ARM64
