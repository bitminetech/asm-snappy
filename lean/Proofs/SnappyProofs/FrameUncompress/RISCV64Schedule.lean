import SnappyProofs.FrameUncompress.RISCV64DataReference
import SnappyProofs.FrameUncompress.RISCV64IdentifierLoop
import SnappyProofs.FrameUncompress.RISCV64ChecksumPhase

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open Snappy.ReadLength.RISCV64 (Event site)
open Snappy.Crc32c.RISCV64 (maskedOutput)
open SnappyReference EthLib.Networking.Snappy

def identifierPhaseTrace (p : Placement) (used width : Nat) : List Event :=
  [site p.code 344 2, site p.code 346 4] ++
    if width = 6 then identifierTrace p (used + 4) 0 6 ++
      if identifierMatch p (used + 4) 0 6 then advanceEvents p else [] else []

def rawDataTrace (p : Placement) (used width : Nat) (out : ByteArray) : List Event :=
  let len := width - 4
  rawPhaseTrace p used out len ++
    if (rawFailure (phaseQuota p out) len).isSome then [] else
      checksumPhaseTrace p used out.size (bodyBytes p (used + 8) len)

def compressedDataTrace (p : Placement) (used width : Nat) (out : ByteArray) : List Event :=
  compressedReaderTrace p used width ++
    match compressedLength p used width with
    | none => []
    | some (n, taken) =>
      if 65536 < n ∨ phaseQuota p out < n then [] else
      compressedPayloadTrace p used out.size (width - 4) n taken ++
        match packedResult p used (width - 4) n taken with
        | none => []
        | some chunk => checksumPhaseTrace p used out.size chunk

def dispatchedTrace (p : Placement) (used width : Nat) (out : ByteArray) (tag : UInt8) : List Event :=
  if tag = streamIdentifierType then identifierPhaseTrace p used width else
  if 1 < tag.toNat then advanceEvents p else
  if width < 4 then [] else dataTrace p (used + 4) ++
    if tag = compressedType then compressedDataTrace p used width out else rawDataTrace p used width out

def chunkSchedule (p : Placement) (used : Nat) (out : ByteArray) : List Event :=
  match remaining p.bytes used with
  | tag :: a :: b :: c :: _ =>
    let size := (widthWord a b c).toNat
    frontTrace p used out.size tag size ++
      if (used = 0 ∧ tag.toNat ≠ 255) ∨ unsupportedTag tag ∨ p.bytes.size < used + 4 + size then []
      else dispatchedTrace p used size out tag
  | _ => gateTrace p used out.size

theorem uniqueLoopSchedule (p : Placement) (exits : List Event) (fuel used : Nat) (out : ByteArray)
    {a b : List Event}
    (first : loopSchedule p.bytes p.length (fun u data trace => trace = chunkSchedule p u data) exits fuel used out a)
    (next : loopSchedule p.bytes p.length (fun u data trace => trace = chunkSchedule p u data) exits fuel used out b) :
    a = b := by
  induction fuel generalizing used out a b with
  | zero =>
    unfold loopSchedule at first next
    by_cases h : out.size = p.length
    · rw [ite_eq_left h] at first next
      exact first.trans next.symm
    · rw [ite_eq_right h] at first next
      exact first.trans next.symm
  | succ fuel ih =>
    unfold loopSchedule at first next
    by_cases h : out.size = p.length
    · rw [ite_eq_left h] at first next
      exact first.trans next.symm
    · rw [ite_eq_right h] at first next
      cases s : nextChunk (p.length - out.size) (decide (used = 0)) (remaining p.bytes used) with
      | error why =>
        rw [s] at first next
        exact first.trans next.symm
      | ok packet =>
        rw [s] at first next
        obtain ⟨head, tail, headEq, witness, trace⟩ := first
        obtain ⟨other, rest, otherEq, evidence, same⟩ := next
        rw [trace, same, headEq, otherEq, ih _ _ witness evidence]

end Snappy.FrameUncompress.RISCV64
