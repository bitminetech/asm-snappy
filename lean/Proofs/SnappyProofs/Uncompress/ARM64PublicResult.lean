import SnappyProofs.Uncompress.ARM64Expected
import SnappyProofs.UncompressBlock.EthLibElements
import SnappyProofs.UncompressBlock.EthLibMetadata
import SnappyProofs.ReadLength.PublicPreamble

namespace Snappy.Uncompress.ARM64

open Snappy.UncompressBlock
open EthLib.Networking.Snappy

def metadataResultSize : Nat → Nat → List HeaderObservation → Option Nat
  | produced, remaining, [] => if remaining = 0 then some produced else none
  | _, remaining, head :: tail =>
    match head.next with
    | none => none
    | some (advance, produced) => metadataResultSize produced (remaining - 1 - advance) tail

private theorem metadata_result_size (declared : Nat) (input : List UInt8) (output : ByteArray) (fuel : Nat) :
    ((decompressElements declared input output fuel).toOption.map ByteArray.size) =
      metadataResultSize output.size input.length (encodingMetadata declared input output.size fuel) := by
  induction fuel generalizing input output with
  | zero =>
    cases input <;> simp [decompressElements, encodingMetadata, metadataResultSize, Except.toOption]
  | succ fuel ih =>
    cases input with
    | nil => simp [decompressElements, encodingMetadata, metadataResultSize, Except.toOption]
    | cons tag rest =>
      rw [decompressElements_first, encodingMetadata]
      let observed := observeHeader declared output.size tag rest
      have next := observeHeader_matches declared output tag rest
      change (Option.bind (relativeElement declared tag rest output)
        (fun result => (decompressElements declared (rest.drop result.1) result.2 fuel).toOption)).map _ =
        metadataResultSize output.size (rest.length + 1) (observed :: _)
      change (relativeElement declared tag rest output).map (fun result => (result.1, result.2.size)) = observed.next at next
      cases action : relativeElement declared tag rest output with
      | none =>
        have stop : observed.next = none := next.symm.trans (by rw [action]; rfl)
        simp [stop, metadataResultSize]
      | some result =>
        have proceed : observed.next = some (result.1, result.2.size) := next.symm.trans (by rw [action]; rfl)
        have extra : (observeHeader declared output.size tag rest).next = _ := proceed
        simp only [metadataResultSize, proceed, extra, Option.bind, Nat.add_sub_cancel]
        rw [ih, List.length_drop]

theorem block_success_public {left right : List UInt8} {declared : Nat}
    (counts : left.length = right.length)
    (same : encodingMetadata declared left 0 left.length = encodingMetadata declared right 0 right.length) :
    (SnappyReference.uncompressBlock left declared).toOption.isSome =
      (SnappyReference.uncompressBlock right declared).toOption.isSome := by
  have observe input :
      (SnappyReference.uncompressBlock input declared).toOption.isSome =
        decide (((decompressElements declared input ByteArray.empty input.length).toOption.map ByteArray.size) =
          some declared) := by
    unfold SnappyReference.uncompressBlock
    cases reply : decompressElements declared input ByteArray.empty input.length with
    | error reason => rfl
    | ok bytes =>
      by_cases sameSize : bytes.size = declared <;>
        simp [Except.mapError, bind, Except.bind, Except.toOption, sameSize]
  rw [observe left, observe right, metadata_result_size, metadata_result_size]
  change decide (metadataResultSize 0 left.length (encodingMetadata declared left 0 left.length) = some declared) =
    decide (metadataResultSize 0 right.length (encodingMetadata declared right 0 right.length) = some declared)
  rw [same]
  exact congrArg (fun length => decide (metadataResultSize 0 length
    (encodingMetadata declared right 0 right.length) = some declared)) counts

end Snappy.Uncompress.ARM64
