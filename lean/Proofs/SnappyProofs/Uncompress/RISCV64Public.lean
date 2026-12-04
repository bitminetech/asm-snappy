import SnappyProofs.Uncompress.RISCV64Schedule
import SnappyProofs.Uncompress.RISCV64PublicSpec
import SnappyProofs.Uncompress.ARM64PublicResult
import SnappyProofs.UncompressBlock.RISCV64Public

noncomputable section

namespace Snappy.Uncompress.RISCV64

open Snappy.UncompressBlock (HeaderObservation encodingMetadata)
open Snappy.ReadLength.RISCV64 (Event)

private theorem fixedGeometry {a b : Placement} (same : PublicPlacement a b) :
    {a with bytes := []} = {b with bytes := []} := by
  cases a
  cases b
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, _, _, _⟩ := same
  rfl

private theorem decoderSchedulePublic {a b : Placement} (equalFields : PublicPlacement a b) {n used : Nat}
    (left : SnappyReference.readLength a.bytes = some (n, used))
    (right : SnappyReference.readLength b.bytes = some (n, used)) (fit : ¬a.capacity < 24 + n) :
    decoderSchedule a n used = decoderSchedule b n used := by
  have control := equalFields.control
  unfold decoderControl at control
  rw [left, right] at control
  have rightFit : ¬b.capacity < 24 + n := equalFields.capacity ▸ fit
  simp only [ite_eq_right fit, ite_eq_right rightFit] at control
  let zero : Snappy.UncompressBlock.RISCV64.View := ⟨default, ⟨0, fun _ => 0⟩, default⟩
  let first : Block.Invocation := ⟨decoderLayout a n used, zero⟩
  let last : Block.Invocation := ⟨decoderLayout b n used, zero⟩
  have layouts : Snappy.UncompressBlock.RISCV64.SamePlacement first.place last.place := by
    refine ⟨congrArg decoderBase equalFields.code, ?_, ?_, ?_, ?_⟩
    · simp only [first, last, decoderLayout, Placement.stackAt, equalFields.stack]
    · simp only [first, last, decoderLayout, Placement.stackAt, equalFields.stack]
    · simp only [first, last, decoderLayout, Placement.source, equalFields.input]
    · simp only [first, last, decoderLayout, Placement.destination, equalFields.output]
  exact Snappy.UncompressBlock.RISCV64.public_schedule_eq (a := first) (b := last) ⟨layouts, rfl, control⟩

private theorem decodingSuccessPublic {a b : Placement} (equalFields : PublicPlacement a b) {n used : Nat}
    (left : SnappyReference.readLength a.bytes = some (n, used))
    (right : SnappyReference.readLength b.bytes = some (n, used)) (fit : ¬a.capacity < 24 + n) :
    (SnappyReference.uncompressBlock (a.bytes.drop used) n).toOption.isSome =
      (SnappyReference.uncompressBlock (b.bytes.drop used) n).toOption.isSome := by
  have same := equalFields.semantic
  unfold metadata at same
  rw [left, right] at same
  have rightFit : ¬b.capacity < 24 + n := equalFields.capacity ▸ fit
  simp only [ite_eq_right fit, ite_eq_right rightFit] at same
  exact Snappy.Uncompress.ARM64.block_success_public (by rw [List.length_drop, List.length_drop, equalFields.length]) same

theorem schedulesPublic {a b : Placement} (equalFields : PublicPlacement a b) :
    publicSchedule a = publicSchedule b := by
  have parsed : SnappyReference.readLength a.bytes = SnappyReference.readLength b.bytes := by
    rw [← Snappy.ReadLength.reference_take_five a.bytes, ← Snappy.ReadLength.reference_take_five b.bytes, equalFields.preamble]
  have read : readerSchedule a = readerSchedule b := by
    unfold readerSchedule Placement.stackAt
    rw [equalFields.code, equalFields.stack, equalFields.input]
    exact Snappy.ReadLength.RISCV64.expectedTrace_public equalFields.preamble
  unfold publicSchedule sharedSchedule resultSchedule
  rw [read, parsed]
  have setup := congrArg beforeReaderTrace (fixedGeometry equalFields)
  change beforeReaderTrace a = beforeReaderTrace b at setup
  have guard := congrArg (fun p => guardTrace p (SnappyReference.readLength b.bytes).isSome)
    (fixedGeometry equalFields)
  change guardTrace a (SnappyReference.readLength b.bytes).isSome =
    guardTrace b (SnappyReference.readLength b.bytes).isSome at guard
  have ret := congrArg returnTrace (fixedGeometry equalFields)
  change returnTrace a = returnTrace b at ret
  rw [setup, guard, ret]
  cases parsedRight : SnappyReference.readLength b.bytes with
  | none => rfl
  | some pair =>
    obtain ⟨n, used⟩ := pair
    have parsedLeft := parsed.trans parsedRight
    dsimp only
    rw [equalFields.capacity, equalFields.code]
    by_cases insufficient : b.capacity < 24 + n
    · simp only [ite_eq_left insufficient]
    · simp only [ite_eq_right insufficient]
      have fits : ¬a.capacity < 24 + n := equalFields.capacity.symm ▸ insufficient
      rw [decoderSchedulePublic equalFields parsedLeft parsedRight fits,
        decodingSuccessPublic equalFields parsedLeft parsedRight fits]
      have source := congrArg packSourceTrace (fixedGeometry equalFields)
      have output := congrArg packOutputTrace (fixedGeometry equalFields)
      have publish := congrArg publishTrace (fixedGeometry equalFields)
      change packSourceTrace a = packSourceTrace b at source
      change packOutputTrace a = packOutputTrace b at output
      change publishTrace a = publishTrace b at publish
      rw [source, output, publish]

end Snappy.Uncompress.RISCV64
