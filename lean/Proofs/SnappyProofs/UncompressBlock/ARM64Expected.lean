import SnappyProofs.Baseline
import SnappyProofs.UncompressBlock.ARM64Isolation
import SnappyProofs.UncompressBlock.ARM64SourceMetadata

namespace Snappy.UncompressBlock.ARM64

open Arm64

/-- Public state includes the loaded entry and ordinary ABI geometry,
the two Span descriptors, and the source-level element metadata. Literal
input values and all pre-call destination bytes are unrestricted. -/
structure PublicEquivalent (left right : State) : Prop where
  code : left.pc = right.pc
  stack : left.sp = right.sp
  registers : left.regs = right.regs
  flags : left.pstate = right.pstate
  spans : spanWords left = spanWords right
  encoding : publicEncoding left = publicEncoding right

def exposedOutputBase (final : State) : Address := final.regs.regs 4#5
def exposedOutputSize (final : State) : Nat := (final.regs.regs 5#5 - final.regs.regs 4#5).toNat

def outcomeEqual (left right : State) : Prop :=
  left.readReg64 (.gpr 0) = right.readReg64 (.gpr 0) ∧
  (left.readReg64 (.gpr 0) = 0 →
    exposedOutputSize left = exposedOutputSize right ∧ exposedOutputBase left = exposedOutputBase right ∧
      ∀ index < exposedOutputSize left, left.mem.read8 (exposedOutputBase left + BitVec.ofNat 64 index) =
        right.mem.read8 (exposedOutputBase right + BitVec.ofNat 64 index))

/-- ARM64 local entry for the 380-byte linked block decoder. The trusted
caller establishes the Span grants, code mapping and continuation in
CallEntry. Concurrent accesses use disjoint writable grants; the leaf
performs no external action or ownership transfer. -/
def expected : SnappyProofs.CoreContract State (List Access) where
  entry := CallEntry
  runs := CompletedRun
  bound initial := (6 * outputSize initial + 500) * sourceSize initial + 11
  reference := returnedReference
  footprint initial final trace := OwnedTrace initial [] trace ∧ CellsUnchangedOutsideOutput initial final
  abi := PreservesAbi
  effects initial final := stableState final = stableState initial ∧ PermissionsUnchanged initial final
  publicEq := PublicEquivalent
  protectedEq := ProtectedEqual
  sameOutcome := outcomeEqual

end Snappy.UncompressBlock.ARM64
