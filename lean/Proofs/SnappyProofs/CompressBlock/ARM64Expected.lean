import SnappyProofs.Baseline
import SnappyProofs.CompressBlock.ARM64CallSpec

namespace Snappy.CompressBlock.ARM64

open Arm64 SnappyProofs

structure Placement where
  code : Addr
  output : Addr
  cursor : Addr
  sourceLength : Nat
  deriving DecidableEq

structure CallState where
  placement : Placement
  cpu : State

/-- The executable image and all borrowed spans remain mapped for the
call. The caller grants disjoint scratch, output and cursor ownership. -/
structure OwnedEntry (s : CallState) : Prop where
  grants : CallEntry s.placement.code s.cpu
  isolation : ScratchIsolation s.placement.code s.cpu
  output : s.placement.output = callOutput s.cpu
  cursor : s.placement.cursor = s.cpu.readReg64 .x2
  sourceLength : s.placement.sourceLength = callCount s.cpu
  codeFits : s.placement.code.toNat + 824 ≤ 2 ^ 64
  descriptorFits : (s.cpu.readReg64 .x0).toNat + 16 ≤ 2 ^ 64
  sourceFits : (callSource s.cpu).toNat + callCount s.cpu ≤ 2 ^ 64
  outputFits : s.placement.output.toNat + SnappyReference.blockBound (callCount s.cpu) ≤ 2 ^ 64
  cursorFits : s.placement.cursor.toNat + 8 ≤ 2 ^ 64
  descriptorAligned : (s.cpu.readReg64 .x0).toNat % 8 = 0
  cursorAligned : s.placement.cursor.toNat % 8 = 0
  scratchAligned : (s.cpu.readReg64 .x1).toNat % 2 = 0
  stackAligned : s.cpu.sp.toNat % 16 = 0
  returnAligned : (s.cpu.readReg64 .lr).toNat % 4 = 0
  cursorSeparateDescriptor : ∀ a, InExtent s.placement.cursor 8 a →
    ¬InExtent (s.cpu.readReg64 .x0) 16 a
  cursorSeparateSource : ∀ a, InExtent s.placement.cursor 8 a →
    ¬InExtent (callSource s.cpu) (callCount s.cpu) a

def callRuns (s t : CallState) (steps : Nat) (trace : List Access) : Prop :=
  t.placement = s.placement ∧ Invocation s.placement.code s.cpu t.cpu steps trace

def callReference (s t : CallState) : Prop :=
  t.cpu.status = .Running ∧ t.cpu.readReg64 .x0 = 0 ∧
  ∃ bytes : ByteArray,
    SnappyReference.blockElementsEncoding (callInput s.cpu) bytes ∧
    spanBytes t.cpu.mem s.placement.output bytes.size = bytes.toList ∧
    t.cpu.mem.read64 s.placement.cursor = s.placement.output + BitVec.ofNat 64 bytes.size

def callFootprint (s t : CallState) (trace : List Access) : Prop :=
  (∀ a ∈ trace, a.within (readableCall s.cpu) (writableCall s.cpu) (fun addr => ¬OutsideCode s.placement.code addr)) ∧
  ∃ n ≤ SnappyReference.blockBound (callCount s.cpu),
    t.cpu.mem.read64 s.placement.cursor = s.placement.output + BitVec.ofNat 64 n ∧
    ∀ loc, Away s.placement.output n loc → Away (s.cpu.readReg64 .x1) 32768 loc →
      Away s.placement.cursor 8 loc → t.cpu.mem.cells loc = s.cpu.mem.cells loc

def callABI (s t : CallState) : Prop :=
  PreservesAbi s.cpu t.cpu ∧ t.cpu.pc = s.cpu.readReg64 .lr

def callEffects (s t : CallState) : Prop :=
  t.cpu.trace = s.cpu.trace ∧ t.cpu.fs = s.cpu.fs ∧ t.cpu.oracleIdx = s.cpu.oracleIdx ∧
  ∀ loc, t.cpu.mem.perm loc = s.cpu.mem.perm loc

def publicEq (s t : CallState) : Prop :=
  s.placement = t.placement ∧ PublicCallAgree s.cpu t.cpu

def sameOutcome (s t : CallState) : Prop :=
  s.cpu.readReg64 .x0 = t.cpu.readReg64 .x0 ∧
  ∃ n ≤ SnappyReference.blockBound s.placement.sourceLength,
    s.cpu.mem.read64 s.placement.cursor = s.placement.output + BitVec.ofNat 64 n ∧
    t.cpu.mem.read64 t.placement.cursor = t.placement.output + BitVec.ofNat 64 n ∧
    spanBytes s.cpu.mem s.placement.output n = spanBytes t.cpu.mem t.placement.output n

def contract : CoreContract CallState (List Access) where
  entry := OwnedEntry
  runs := callRuns
  bound := fun s => retirementBound (callCount s.cpu)
  reference := callReference
  footprint := callFootprint
  abi := callABI
  effects := callEffects
  publicEq := publicEq
  protectedEq := publicEq
  sameOutcome := sameOutcome

/-- The independently evaluated specification for the linked ARM64 leaf. -/
def expected : Prop := SnappyProofs.Equal contract

end Snappy.CompressBlock.ARM64
