import SnappyProofs.FrameUncompress.RISCV64VerifyOwnership
import SnappyProofs.FrameUncompress.RISCV64PayloadOwnership

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open Snappy.ReadLength.RISCV64 (Event site)
open Snappy.UncompressBlock.RISCV64 (PrefixCovered)
open SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (maskedOutput)

def checksumPhaseTrace (p : Placement) (used produced : Nat) (chunk : ByteArray) : List Event :=
  verifyPayloadTrace p produced chunk (suppliedChecksum p (used + 4)) ++
    if maskedOutput chunk = suppliedChecksum p (used + 4) then advanceEvents p else []

theorem advanceOwned {start : Invocation} (entry : Entry start) (prior : List Event) :
    Owned start.place prior (advanceEvents start.place) :=
  Owned.cons (wrapperFetch entry _ (by decide))
    (Owned.cons (wrapperFetch entry _ (by decide)) (wrapperFetch entry _ (by decide)))

def AfterBody (start : Invocation) (next : Cursor start) (used : Nat) (old : ByteArray)
    (result : Except SnappyReference.Refusal ByteArray) : Prop :=
  match result with
  | .ok chunk => LoopReady start next used (old ++ chunk)
  | .error why => Rejected start next why

def answerCharge (quota : Nat) : Except SnappyReference.Refusal ByteArray → Nat
  | .ok chunk => chunk.size
  | .error _ => quota

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 50000 in
theorem replayChecksumPhase {start : Invocation} (entry : Entry start) (current : Cursor start)
    {used width : Nat} {old chunk : ByteArray}
    (ready : AtChecksum start current used old chunk (suppliedChecksum start.place (used + 4)))
    (sizeWord : (current.cpu.reg 24).toNat = width)
    (fits : used + 4 + width ≤ start.place.bytes.size)
    (prior : List Event) (pointer : StackWritten start.place prior 12)
    (size : StackWritten start.place prior 13) (digest : StackWritten start.place prior 14)
    (written : PrefixCovered (start.place.output + BitVec.ofNat 64 (24 + old.size)) prior chunk.size) :
    ∃ next : Cursor start,
      Path start.place.code (checksumPhaseTrace start.place used old.size chunk) current.machine next.machine ∧
      Owned start.place prior (checksumPhaseTrace start.place used old.size chunk) ∧
      AfterBody start next (used + 4 + width) old
        (checksumAnswer start.place used chunk) := by
  obtain ⟨checked, path, _, reg, phase⟩ := verifyPayload entry current ready
  have owns := verifyOwned entry current ready prior pointer size digest written
  unfold checksumAnswer
  by_cases matchesDigest : maskedOutput chunk = suppliedChecksum start.place (used + 4)
  · rw [ite_eq_left matchesDigest] at phase
    obtain ⟨next, advance, finished⟩ := resumeLoop entry checked phase
      ((congrArg BitVec.toNat reg).trans sizeWord) fits
    have trace : checksumPhaseTrace start.place used old.size chunk =
        verifyPayloadTrace start.place old.size chunk (suppliedChecksum start.place (used + 4)) ++ advanceEvents start.place := by
      simp only [checksumPhaseTrace, ite_eq_left matchesDigest]
    have answer : AfterBody start next (used + 4 + width) old (.ok chunk) := finished
    refine ⟨next, trace.symm ▸ path.append advance, ?_, ?_⟩
    · rw [trace]
      exact owns.append (advanceOwned entry _)
    · simpa only [ite_eq_left matchesDigest] using answer
  · rw [ite_eq_right matchesDigest] at phase
    rw [checksumPhaseTrace, ite_eq_right matchesDigest, List.append_nil, ite_eq_right matchesDigest]
    exact ⟨checked, path, owns, phase⟩

end Snappy.FrameUncompress.RISCV64
