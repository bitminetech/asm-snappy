import SnappyProofs.Baseline
import SnappyProofs.UncompressBlock.RISCV64Policy
import SnappyProofs.UncompressBlock.RISCV64Ownership

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

def RawOutput (view : View) (base : Addr) (bytes : ByteArray) : Prop :=
  ∀ index, index < bytes.size →
    view.machine.mem.get? (addressAt base index).toNat = some bytes[index]!.toBitVec

def ReferenceResult (start final : Invocation) : Prop :=
  let result := (modeledReference start).toOption
  final.start.registers.reg 10 = statusValue result.isSome ∧
    ∀ bytes, result = some bytes → bytes.size = start.place.output.size ∧
      RawOutput final.start start.place.output.base bytes

def Footprint (start : Invocation) (trace : List Event) : Prop :=
  (∀ event ∈ trace, ∀ op ∈ event, InFootprint start.place op) ∧
    OwnsEvents (BorrowedByte start.place) [] trace

def AbiPreserved (start final : Invocation) : Prop :=
  final.start.registers.pc = start.start.registers.reg 1 ∧
    ∀ r, PreservedRegister r → final.start.registers.reg r = start.start.registers.reg r

def NoOtherEffects (start final : Invocation) : Prop :=
  SystemRegistersAgree start.start.machine final.start.machine ∧
    final.start.machine.sailOutput = start.start.machine.sailOutput ∧
    ∀ address, ¬PermittedWrite start.place address 1 →
      final.start.machine.mem.get? address.toNat = start.start.machine.mem.get? address.toNat

def SamePlacement (a b : Placement) : Prop :=
  a.code = b.code ∧ a.sourceHeader = b.sourceHeader ∧ a.outputHeader = b.outputHeader ∧
    a.source = b.source ∧ a.output = b.output

/-- Only buffer geometry, return context, and source-level encoding metadata
are public. The transcript omits literal bytes and does not inspect old output. -/
def PublicEq (a b : Invocation) : Prop :=
  SamePlacement a.place b.place ∧ a.start.registers.reg 1 = b.start.registers.reg 1 ∧
    publicEncoding a.place = publicEncoding b.place

def ProtectedEq (a b : Invocation) : Prop :=
  SamePlacement a.place b.place ∧ a.start.registers.reg 1 = b.start.registers.reg 1 ∧ a.place.input = b.place.input

def SameOutcome (a b : Invocation) : Prop :=
  a.start.registers.reg 10 = b.start.registers.reg 10 ∧
    (a.start.registers.reg 10 = 0#64 → ∀ index, index < a.place.output.size →
      a.start.machine.mem.get? (addressAt a.place.output.base index).toNat =
        b.start.machine.mem.get? (addressAt b.place.output.base index).toNat)

def expected : SnappyProofs.CoreContract Invocation (List Event) where
  entry := Entry
  runs := callRuns
  bound := instructionBound
  reference := ReferenceResult
  footprint start _ trace := Footprint start trace
  abi := AbiPreserved
  effects := NoOtherEffects
  publicEq := PublicEq
  protectedEq := ProtectedEq
  sameOutcome := SameOutcome

end Snappy.UncompressBlock.RISCV64
