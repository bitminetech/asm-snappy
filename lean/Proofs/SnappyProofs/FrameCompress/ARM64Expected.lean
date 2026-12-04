import SnappyProofs.Baseline
import SnappyProofs.FrameCompress.ARM64Loader
import SnappyProofs.CompressBlock.ARM64LayoutSpec

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region)
open Snappy.UncompressBlock.ARM64 (Access AccessKind)

def CallEntry (s : Invocation) : Prop :=
  Entry s ∧ CalleeImages s.place s.cpu.mem

def offsetByte (base : Addr) (size : Nat) (address : Addr) : Prop :=
  ∃ index < size, address = base + BitVec.ofNat 64 index

def regionByte (r : Region) (address : Addr) : Prop :=
  offsetByte r.base r.size address

def reads (s : Invocation) (a : Addr) : Prop :=
  regionByte (inputHeader s.place) a ∨
  offsetByte s.place.source.base s.place.input.size a ∨
  regionByte (crcTableRegion s.place) a ∨
  offsetByte s.place.scratch.base 8 a ∨
  offsetByte s.place.scratch.base s.place.scratchCapacity a ∨
  offsetByte s.place.target.base 8 a ∨
  regionByte (frameRegion s) a

def writes (s : Invocation) (a : Addr) : Prop :=
  regionByte (frameRegion s) a ∨
  offsetByte s.place.scratch.base s.place.scratchCapacity a ∨
  offsetByte s.place.target.base s.place.outputCapacity a

def fetches (s : Invocation) (a : Addr) : Prop :=
  ∃ r ∈ executable s.place, regionByte r a

def accessGrant (s : Invocation) (access : Access) : Prop :=
  ∀ i < access.bytes,
    let address := access.base + BitVec.ofNat 64 i
    match access.kind with
    | .fetch => fetches s address
    | .read => reads s address
    | .write => writes s address

/-- One retirement from executable memory in the pinned ARM64 model. The
observation is the fetched instruction and its actual data addresses. -/
structure Retired (base : Addr) (before after : State) (seen : List Access) : Prop where
  instruction : ∃ op : Instr, before.status = .Running ∧
    (program base).fetchMem before.mem before.pc = some op ∧
    (program base).evalInst op before = after ∧ seen = instructionAccess before op

/-- Execution stops on its first retirement to the caller's continuation.
The loader keeps that address outside the wrapper and the two callees. -/
inductive CompleteTrace (base stop : Addr) : State → State → Nat → List Access → Prop where
  | returned (site : after.pc = stop) (last : Retired base before after seen) :
    CompleteTrace base stop before after 1 seen
  | more (site : mid.pc ≠ stop) (step : Retired base before mid seen)
      (tail : CompleteTrace base stop mid after count rest) :
    CompleteTrace base stop before after (count + 1) (seen ++ rest)

def completed (before after : Invocation) (count : Nat) (trace : List Access) : Prop :=
  after.place = before.place ∧ CompleteTrace before.place.code (before.cpu.readReg64 .lr) before.cpu after.cpu count trace

def capacityRefused (s : Invocation) : Prop :=
  s.place.scratchCapacity < scratchBytes ∨
    s.place.outputCapacity < 24 + SnappyReference.frameBound s.place.input.size

def bodySize (s : Invocation) : Nat :=
  (s.cpu.mem.read64 (s.place.target.base + 16#64)).toNat

def bodyBytes (s : Invocation) : List UInt8 :=
  List.ofFn fun i : Fin (bodySize s) =>
    UInt8.ofBitVec (s.cpu.mem.read8 (s.place.target.base + 24#64 + BitVec.ofNat 64 i.val))

def reference (before after : Invocation) : Prop :=
  (capacityRefused before ∧ after.cpu.readReg64 .x0 = 1) ∨
    (¬capacityRefused before ∧ after.cpu.readReg64 .x0 = 0 ∧
      after.cpu.mem.read64 (after.place.target.base + 8#64) = 24#64 ∧
      24 + bodySize after ≤ before.place.outputCapacity ∧
      SnappyReference.frameEncoding before.place.input (bodyBytes after).toByteArray)

def stableRuntime (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0#64, sp := 0#64, pstate := .zero, mem := .empty, status := .Running }

def abi (before after : Invocation) : Prop :=
  after.cpu.pc = before.cpu.readReg64 .lr ∧ after.cpu.sp = before.cpu.sp ∧
    after.cpu.status = .Running ∧ stableRuntime after.cpu = stableRuntime before.cpu ∧
    (∀ index : BitVec 5, 19 ≤ index.toNat → index.toNat ≤ 30 →
      after.cpu.readReg64 (.gpr index) = before.cpu.readReg64 (.gpr index))

def memoryEffects (before after : Invocation) : Prop :=
  (∀ a, after.cpu.mem.perm a = before.cpu.mem.perm a) ∧
  (∀ a, ¬writes before a → after.cpu.mem.cells a = before.cpu.mem.cells a) ∧
  (capacityRefused before →
    ∀ a, ¬regionByte (frameRegion before) a → after.cpu.mem.cells a = before.cpu.mem.cells a)

def footprint (before after : Invocation) (trace : List Access) : Prop :=
  (∀ access ∈ trace, accessGrant before access) ∧ memoryEffects before after

def bound (s : Invocation) : Nat :=
  53 + (128 + 14 * 65536 + Snappy.CompressBlock.ARM64.retirementBound 65536) * s.place.input.size

/-- Compression exposes data-dependent match positions. The entire declared
source bytes, capacities and address geometry are public. Entry imposes
no initial values on unused output bytes, workspace bytes or stack bytes. -/
def publicEq (left right : Invocation) : Prop :=
  left.place = right.place ∧ left.cpu.sp = right.cpu.sp ∧
    left.cpu.readReg64 .lr = right.cpu.readReg64 .lr

/-- Native revocation and concurrent mutation are excluded by the entry grants
through the final retirement. Unrelated ordinary memory may vary. -/
def protectedEq (left right : Invocation) : Prop :=
  publicEq left right ∧ ∀ a, fetches left a → left.cpu.mem.read8 a = right.cpu.mem.read8 a

def sameOutcome (left right : Invocation) : Prop :=
  left.cpu.readReg64 .x0 = right.cpu.readReg64 .x0 ∧
  (left.cpu.readReg64 .x0 = 0 →
    bodySize left = bodySize right ∧ bodyBytes left = bodyBytes right)

def expected : SnappyProofs.CoreContract Invocation (List Access) where
  entry := CallEntry
  runs := completed
  bound := bound
  reference := reference
  footprint := footprint
  abi := abi
  effects := fun before after => stableRuntime after.cpu = stableRuntime before.cpu
  publicEq := publicEq
  protectedEq := protectedEq
  sameOutcome := sameOutcome

end Snappy.FrameCompress.ARM64
