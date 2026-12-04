import SnappyProofs.FrameUncompress.RISCV64Schedule
import SnappyProofs.FrameUncompress.RISCV64Cost
import SnappyProofs.FrameUncompress.RISCV64PackedOwnership
import SnappyProofs.FrameUncompress.RISCV64CompressedReaderOwnership

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (PrefixCovered)
open SnappyProofs.RISCV64Scalar

attribute [local irreducible] checksumAnswer

theorem compressedReaderSlots (p : Placement) (used width : Nat) :
    StackWritten p (compressedReaderTrace p used width) 10 ∧
    StackWritten p (compressedReaderTrace p used width) 11 := by
  unfold compressedReaderTrace
  exact ⟨(readerSetup10 p).extend.extend, (readerSetup11 p).extend.extend⟩

theorem compressedPayloadSlots (p : Placement) (used preceding size n taken : Nat) :
    StackWritten p (compressedPayloadTrace p used preceding size n taken) 12 ∧
    StackWritten p (compressedPayloadTrace p used preceding size n taken) 13 := by
  unfold compressedPayloadTrace
  exact ⟨(packedDest12 p).prepend.extend.extend.extend, (packedDest13 p).prepend.extend.extend.extend⟩

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
theorem replayPackedBody {start : Invocation} (entry : Entry start)
    {origin before : Cursor start} {used width : Nat} {old : ByteArray}
    (ready : DataPrelude start origin before used width old 256)
    (reader : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract)
    (block : SnappyProofs.Equal blockExpected)
    (past : List Event) (digest : StackWritten start.place past 14) :
    ∃ next : Cursor start,
      Path start.place.code (compressedDataTrace start.place used width old) before.machine next.machine ∧
      Owned start.place past (compressedDataTrace start.place used width old) ∧
      AfterBody start next (used + 4 + width) old
        (packedDataAnswer start.place used width (phaseQuota start.place old)) ∧
      (compressedDataTrace start.place used width old).length ≤
        width * (7 * start.place.bytes.size + 7 * start.place.length + 44) +
          11 * answerCharge (phaseQuota start.place old) (packedDataAnswer start.place used width (phaseQuota start.place old)) + 190 := by
  let p := start.place
  let packed := width - 4
  let load := compressedReaderTrace p used width
  have minWidth := ready.checksumSize
  have notShort : ¬width < 4 := by omega
  have fits := ready.available
  have bodyFits : used + 8 + packed ≤ p.bytes.size := by change used + 8 + (width - 4) ≤ start.place.bytes.size; omega
  have room := ready.layout.enough
  obtain ⟨parsed, path, phase⟩ := compressedReader entry ready reader
  have owns := compressedReaderOwned entry ready past
  have cost : load.length ≤ 96 := readerCost start.place used width
  have slots := compressedReaderSlots p used width
  unfold ReaderPhase at phase
  unfold compressedDataTrace packedDataAnswer
  simp only [ite_eq_right notShort]
  cases preamble : compressedLength p used width with
  | none =>
    change Path p.code load before.machine parsed.machine at path
    change compressedLength p used width = none at preamble
    simp only [show compressedLength start.place used width = none from preamble, List.append_nil] at phase ⊢
    exact ⟨parsed, path, owns, phase, by exact Nat.le_trans (readerCost start.place used width) (by omega)⟩
  | some decoded =>
    obtain ⟨n,taken⟩ := decoded
    have parseEq : compressedLength start.place used width = some (n, taken) := preamble
    simp only [parseEq] at phase ⊢
    by_cases large : 65536 < n
    · have route : 65536 < n ∨ phaseQuota start.place old < n := .inl large
      simp only [ite_eq_left large] at phase
      simp only [ite_eq_left large, ite_eq_left route, List.append_nil]
      exact ⟨parsed, path, owns, phase, by exact Nat.le_trans (readerCost start.place used width) (by omega)⟩
    · by_cases over : phaseQuota start.place old < n
      · have route : 65536 < n ∨ phaseQuota start.place old < n := .inr over
        simp only [ite_eq_right large, ite_eq_left over] at phase
        simp only [ite_eq_right large, ite_eq_left over, ite_eq_left route, List.append_nil]
        exact ⟨parsed, path, owns, phase, by exact Nat.le_trans (readerCost start.place used width) (by omega)⟩
      · have allowed : ¬(65536 < n ∨ phaseQuota start.place old < n) := fun h => h.elim large over
        simp only [ite_eq_right large, ite_eq_right over] at phase
        simp only [ite_eq_right large, ite_eq_right over, ite_eq_right allowed]
        have src10 := slots.1.prepend (front := past)
        have src11 := slots.2.prepend (front := past)
        obtain ⟨unpacked, bodyPath, body⟩ := compressedPayload entry parsed phase room bodyFits block
        have bodyOwn := compressedPayloadOwned entry parsed phase room bodyFits (past ++ load) src10 src11 block
        let extract := compressedPayloadTrace p used old.size packed n taken
        have subcost : extract.length ≤ (packed - taken) * (7 * (packed - taken) + 7 * n + 44) + 40 := body.steps
        have scalarBound : (packed - taken) * (7 * (packed - taken) + 7 * n + 44) ≤
            width * (7 * start.place.bytes.size + 7 * start.place.length + 44) := by
          apply Nat.mul_le_mul
          · dsimp [packed]; omega
          · have nBound := phase.outputSize
            change 7 * (width - 4 - taken) + 7 * n + 44 ≤ 7 * start.place.bytes.size + 7 * start.place.length + 44
            omega
        have middleBound : extract.length ≤
            width * (7 * start.place.bytes.size + 7 * start.place.length + 44) + 40 :=
          Nat.le_trans subcost (Nat.add_le_add_right scalarBound _)
        have answer := body.phase
        have outputSlots := compressedPayloadSlots p used old.size packed n taken
        cases outcome : packedResult p used packed n taken with
        | none =>
          simp only [show packedResult start.place used (width - 4) n taken = none from outcome, List.append_nil] at answer ⊢
          refine ⟨unpacked, path.append bodyPath, ?_, answer, ?_⟩
          · simpa only [List.append_assoc] using owns.append bodyOwn
          · rw [List.length_append]
            change load.length + extract.length ≤ _
            omega
        | some chunk =>
          simp only [show packedResult start.place used (width - 4) n taken = some chunk from outcome] at answer ⊢
          obtain ⟨outputSize, checksum, covered⟩ := answer
          have bytes : PrefixCovered (p.output + BitVec.ofNat 64 (24 + old.size))
              ((past ++ load) ++ extract) chunk.size := fun i smaller => (covered i smaller).prepend
          have word := body.encoded.trans (Nat.sub_add_cancel minWidth)
          obtain ⟨next, tailPath, tailOwn, conclude⟩ := replayChecksumPhase (used := used) (width := width) (old := old) (chunk := chunk) entry unpacked checksum word fits
            ((past ++ load) ++ extract) outputSlots.1.prepend outputSlots.2.prepend digest.extend.extend bytes
          refine ⟨next, ?_, ?_, ?_, ?_⟩
          · simpa only [List.append_assoc] using (path.append bodyPath).append tailPath
          · have verifiedTail : Owned p (past ++ (load ++ extract)) (checksumPhaseTrace p used old.size chunk) := by
              rw [← List.append_assoc]
              exact tailOwn
            simpa only [List.append_assoc] using (owns.append bodyOwn).append verifiedTail
          · exact conclude
          · have tailCost := verifyCost p used old.size chunk
            unfold checksumAnswer
            rw [List.length_append, List.length_append]
            change load.length + (extract.length + (checksumPhaseTrace p used old.size chunk).length) ≤ _
            have nBound := phase.outputSize
            have quotaBound : n ≤ phaseQuota start.place old := Nat.le_of_not_gt over
            split
            · change _ ≤ _ + 11 * chunk.size + 190
              omega
            · change _ ≤ _ + 11 * phaseQuota start.place old + 190
              omega

end Snappy.FrameUncompress.RISCV64
