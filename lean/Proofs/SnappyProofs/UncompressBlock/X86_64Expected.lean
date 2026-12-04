import SnappyProofs.Baseline
import SnappyProofs.UncompressBlock.X86_64PublicPolicy

namespace Snappy.UncompressBlock.X86_64

open X86

def exposedOutputBase (final : Cpu) : Val := final.regs.r9
def exposedOutputSize (final : Cpu) : Nat := (final.regs.r10 - final.regs.r9).toNat

def outcomeEqual (left right : CallState) : Prop :=
  left.cpu.regs.rax = right.cpu.regs.rax ∧
  (left.cpu.regs.rax = 0 →
    exposedOutputSize left.cpu = exposedOutputSize right.cpu ∧
    exposedOutputBase left.cpu = exposedOutputBase right.cpu ∧
    ∀ lane < exposedOutputSize left.cpu,
      left.cpu.mem.read (exposedOutputBase left.cpu + BitVec.ofNat 64 lane) =
        right.cpu.mem.read (exposedOutputBase right.cpu + BitVec.ofNat 64 lane))

def callFootprint (initial : CallState) (trace : List (List Access)) : Prop :=
  ScopedReads initial.cpu [] trace ∧
  ∀ event ∈ trace, ∀ access ∈ event, ∀ lane < access.width,
    let address := access.address + BitVec.ofNat 64 lane
    match access.kind with
    | .fetch => CodeByte initial.cpu address ∧ initial.grants.executable address
    | .read => (PublicRead initial.cpu address ∨ OutputByte initial.cpu address) ∧ initial.grants.readable address
    | .write => OutputByte initial.cpu address ∧ initial.grants.writable address

/-- Local x86-64 entry for the 385-byte linked block decoder. The borrowed
spans, mapped code, return word, and access grants are specified by CallEntry. -/
def expected : SnappyProofs.CoreContract CallState (List (List Access)) where
  entry := CallEntry
  runs initial final steps trace := Completed initial final.cpu trace ∧
    steps = trace.length ∧ final.grants = initial.grants
  bound initial := 556 * sourceSize initial.cpu + 13
  reference initial final := Corresponds initial.cpu final.cpu (reference initial.cpu)
  footprint initial _ trace := callFootprint initial trace
  abi initial final := final.cpu.regs.rsp = initial.cpu.regs.rsp + 8 ∧
    final.cpu.rip = callerLink initial.cpu ∧ final.cpu.ms = none ∧ preserved final.cpu = preserved initial.cpu
  effects initial final := CellsUnchangedOutsideOutput initial.cpu final.cpu ∧ final.grants = initial.grants
  publicEq := PublicEquivalent
  protectedEq := ProtectedEq
  sameOutcome := outcomeEqual

end Snappy.UncompressBlock.X86_64
