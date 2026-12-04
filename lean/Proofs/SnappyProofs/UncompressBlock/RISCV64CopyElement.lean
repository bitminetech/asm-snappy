import SnappyProofs.UncompressBlock.RISCV64CopyHeader
import SnappyProofs.UncompressBlock.RISCV64MatchGuard
import SnappyProofs.UncompressBlock.RISCV64LiteralElement

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)
open EthLib.Networking.Snappy

def copyControlSchedule (place : Placement) (consumed produced : Nat) (tag : UInt8) (field : Nat) : List Event :=
  copyHeaderSchedule place consumed tag ++
    if consumed + copyWidth tag.toNat ≤ place.source.size then
      matchSchedule place produced (copyTagLen tag.toNat)
        (copyTagHigh tag.toNat + field)
    else []

def copyElementSchedule (place : Placement) (consumed produced : Nat) (tag : UInt8) : List Event :=
  copyControlSchedule place consumed produced tag
    (fieldValue (place.input.drop consumed) (copyWidth tag.toNat))

theorem replay_copy_element {call : Invocation} {current : View} {consumed : Nat}
    {produced : ByteArray} (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 126) (tag : UInt8)
    (tagWord : current.registers.reg 17 = tag.toBitVec.zeroExtend 64)
    (kindWord : current.registers.reg 5 = BitVec.ofNat 64 (tag.toNat % 4))
    (copy : tag.toNat % 4 ≠ 0) :
    ∃ next trace, trace = copyElementSchedule call.place consumed produced.size tag ∧ ScopedPath call.place trace current.machine next.machine ∧
      ElementExit call next consumed (relativeElement call.place.output.size tag
        (call.place.input.drop consumed) produced) ∧
      trace.length ≤ 7 * call.place.output.size + 28 := by
  let width := copyWidth tag.toNat
  let rest := call.place.input.drop consumed
  let offset := copyTagHigh tag.toNat + fieldValue rest width
  let length := copyTagLen tag.toNat
  have tagSmall := tag.toBitVec.isLt
  change tag.toNat < 256 at tagSmall
  have widthBound : width ≤ 4 := by unfold width copyWidth; split <;> (first | decide | split <;> decide)
  have lengthBound : length < 2 ^ 64 := by
    unfold length copyTagLen
    split <;> omega
  have highBound : copyTagHigh tag.toNat < 2 ^ 11 := by
    unfold copyTagHigh
    split <;> omega
  have fieldBound : fieldValue rest width < 2 ^ 32 := by
    unfold fieldValue
    have h := EthLib.Base.ByteOrder.ofLE_lt (rest.take width).toArray.toVector
    exact Nat.lt_of_lt_of_le h (by
      rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide]
      apply Nat.pow_le_pow_right (by decide)
      simp
      omega)
  have offsetBound : offset < 2 ^ 64 := by dsimp [offset]; omega
  have restLen : rest.length = call.place.source.size - consumed := by simp [rest, entry.inputSize]
  have agree : width ≤ rest.length ↔ consumed + width ≤ call.place.source.size := by
    rw [restLen]
    have := p.inputBound
    omega
  obtain ⟨field, head, size, headSchedule, path, outcome⟩ := replay_copy_header entry p pc tag tagWord kindWord
  by_cases haveField : consumed + width ≤ call.place.source.size
  · unfold AfterCopyHeader at outcome
    rw [ite_eq_left haveField] at outcome
    obtain ⟨position, atBody, sizeWord, offsetWord⟩ := outcome
    obtain ⟨next, tail, tailSchedule, replay, result⟩ :=
      replay_match_guard entry position atBody sizeWord offsetWord lengthBound offsetBound
    refine ⟨next, head ++ tail, ?_, path.append replay, ?_, ?_⟩
    · rw [copyElementSchedule, copyControlSchedule, ite_eq_left haveField, headSchedule, tailSchedule]
    · unfold relativeElement
      rw [ite_eq_right copy]
      dsimp only
      rw [ite_eq_left (agree.mpr haveField)]
      unfold relativeCopy
      by_cases valid : 0 < offset ∧ offset ≤ produced.size ∧ produced.size + length ≤ call.place.output.size
      · rw [ite_eq_left valid] at result
        obtain ⟨_, bytes, referenced, output⟩ := result
        rw [ite_eq_left valid, referenced]
        exact output
      · rw [ite_eq_right valid] at result
        rw [ite_eq_right valid]
        exact result.2
    · rw [List.length_append]
      by_cases valid : 0 < offset ∧ offset ≤ produced.size ∧ produced.size + length ≤ call.place.output.size
      · rw [ite_eq_left valid] at result
        have bound := valid.2.2
        omega
      · rw [ite_eq_right valid] at result
        have bound := result.1
        omega
  · unfold AfterCopyHeader at outcome
    rw [ite_eq_right haveField] at outcome
    refine ⟨field, head, ?_, path, ?_, by omega⟩
    · rw [copyElementSchedule, copyControlSchedule, ite_eq_right haveField, List.append_nil, headSchedule]
    unfold relativeElement
    rw [ite_eq_right copy]
    dsimp only
    rw [ite_eq_right (fun h => haveField (agree.mp h))]
    exact outcome

end Snappy.UncompressBlock.RISCV64
