import SnappyProofs.UncompressBlock.RISCV64Scoped
import SnappyProofs.UncompressBlock.EthLibMetadata

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

def PreservedRegister (r : Reg) : Prop :=
  r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ (18 ≤ r.toNat ∧ r.toNat ≤ 27)

instance (r : Reg) : Decidable (PreservedRegister r) := by
  unfold PreservedRegister
  infer_instance


def addressAt (base : Addr) (offset : Nat) : Addr := base + BitVec.ofNat 64 offset

def statusOffset (ok : Bool) : Nat := if ok then 294 else 298

def statusWord (ok : Bool) : BitVec 6 := if ok then 0 else 2

def statusValue (ok : Bool) : Addr := (statusWord ok).zeroExtend 64

def perElementBound (call : Invocation) : Nat :=
  7 * call.place.source.size + 7 * call.place.output.size + 44

def instructionBound (call : Invocation) : Nat :=
  call.place.source.size * perElementBound call + 11

def callRuns (start final : Invocation) (steps : Nat) (trace : List Event) : Prop :=
  final.place = start.place ∧ RegistersAgree final.start.machine final.start.registers ∧
    RAMAgrees final.start.memory final.start.machine ∧
    Path start.place.code trace start.start.machine final.start.machine ∧
    final.start.registers.pc = start.start.registers.reg 1 ∧ steps = trace.length

structure ControlHeader where
  tag : UInt8
  field : Nat
  next : Option (Nat × Nat)
  deriving DecidableEq

def headerControl (declared produced : Nat) (tag : UInt8) (rest : List UInt8) : ControlHeader :=
  let width := if tag.toNat % 4 = 0 then tag.toNat / 4 - 59 else copyWidth tag.toNat
  ⟨tag, if width ≤ rest.length then fieldValue rest width else 0,
    (observeHeader declared produced tag rest).next⟩

/-- Projects only parser metadata. Literal payload bytes are skipped using
the length from the tag or its field. A refusal ends the projection. -/
def controlTape (declared : Nat) : List UInt8 → Nat → Nat → List ControlHeader
  | tag :: rest, produced, fuel + 1 =>
    let head := headerControl declared produced tag rest
    head :: match head.next with
      | some (advance, size) => controlTape declared (rest.drop advance) size fuel
      | none => []
  | _, _, _ => []

def publicEncoding (p : Placement) : List ControlHeader := controlTape p.output.size p.input 0 p.source.size

end Snappy.UncompressBlock.RISCV64
