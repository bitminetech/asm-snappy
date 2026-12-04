import SnappyProofs.Baseline
import SnappyProofs.Uncompress.ARM64Path
import SnappyProofs.Uncompress.ARM64Finish

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (ByteView)

def Runs (s finish : Invocation) (steps : Nat) (trace : List Access) : Prop :=
  finish = {s with cpu := finish.cpu} ∧ finish.cpu.status = .Running ∧
    finish.cpu.pc = s.cpu.readReg64 .lr ∧ ActualPath s steps trace s.cpu finish.cpu

def ReferenceAt (s : Invocation) (cpu : State) : Prop :=
  cpu.mem.read64 s.outputBase = s.cpu.mem.read64 s.outputBase ∧
  match SnappyReference.uncompress s.bytes s.capacity with
  | .ok bytes => cpu.readReg64 .x0 = 0#64 ∧
      cpu.mem.read64 (s.outputBase + 8#64) = 24#64 ∧
      cpu.mem.read64 (s.outputBase + 16#64) = BitVec.ofNat 64 bytes.size ∧
      ByteView cpu.mem (s.outputBase + 24#64) bytes
  | .error status => cpu.readReg64 .x0 = BitVec.ofNat 64 status.status

def ReadOnlyByte (s : Invocation) (address : Addr) : Prop :=
  ByteIn s.input address ∨ ByteIn (inputHeaderRegion s) address

def FetchByte (s : Invocation) (address : Addr) : Prop :=
  ByteIn (wrapperRegion s) address ∨ ByteIn (readerRegion s) address ∨ ByteIn (decoderRegion s) address

def CapacityByte (s : Invocation) (address : Addr) : Prop :=
  ByteIn (⟨s.outputBase, 8⟩ : Snappy.ReadLength.ARM64.Region) address

def AccessByte (access : Access) (address : Addr) : Prop :=
  ∃ offset < access.bytes, address = access.base + BitVec.ofNat 64 offset

def Owned (s : Invocation) (preceding : List Access) (access : Access) : Prop :=
  ∀ address, AccessByte access address →
    match access.kind with
    | .fetch => FetchByte s address
    | .write => OutputOwnership s address
    | .read => ReadOnlyByte s address ∨ ByteIn (frameRegion s) address ∨ CapacityByte s address ∨
        (ByteIn (outputRegion s) address ∧ ∃ write ∈ preceding, write.kind = .write ∧ AccessByte write address)

def ForeignDisjoint (s : Invocation) (access : Access) : Prop :=
  ∀ address, AccessByte access address → ∀ foreign : Access, AccessByte foreign address →
    (∀ a, AccessByte foreign a →
      ¬OutputOwnership s a ∧ (foreign.kind = .write → ¬(FetchByte s a ∨ ReadOnlyByte s a))) →
    access.kind ≠ .write ∧ foreign.kind ≠ .write

def Footprint (s finish : Invocation) (trace : List Access) : Prop :=
  (∀ before access after, trace = before ++ access :: after → Owned s before access ∧ ForeignDisjoint s access) ∧
  ∀ address, ¬ OutputOwnership s address → finish.cpu.mem.cells address = s.cpu.mem.cells address

def ABI (s finish : Invocation) : Prop := FinalABI s finish.cpu ∧ finish.cpu.vregs = s.cpu.vregs

structure PlatformEffects (s finish : Invocation) : Prop where
  permissions : ∀ address, finish.cpu.mem.perm address = s.cpu.mem.perm address
  filesystem : finish.cpu.fs = s.cpu.fs
  trace : finish.cpu.trace = s.cpu.trace
  oracle : finish.cpu.oracleIdx = s.cpu.oracleIdx

def blockMetadata (s : Invocation) : List Snappy.UncompressBlock.HeaderObservation :=
  match readerAnswer s with
  | none => []
  | some (n, used) =>
    let tail := s.bytes.toList.drop used
    if s.capacity < 24 + n then [] else Snappy.UncompressBlock.encodingMetadata n tail 0 tail.length

structure PublicEq (left right : Invocation) : Prop where
  code : left.cpu.pc = right.cpu.pc
  stack : left.cpu.sp = right.cpu.sp
  registers : left.cpu.regs = right.cpu.regs
  flags : left.cpu.pstate = right.cpu.pstate
  inputHeader : left.inputHeader = right.inputHeader
  input : left.input = right.input
  output : left.outputBase = right.outputBase
  capacity : left.capacity = right.capacity
  length : left.bytes.size = right.bytes.size
  preamble : left.bytes.toList.take 5 = right.bytes.toList.take 5
  metadata : blockMetadata left = blockMetadata right

structure ProtectedEq (left right : Invocation) : Prop where
  view : PublicEq left right
  encoded : left.bytes = right.bytes

def OutcomeEq (left right : Invocation) : Prop :=
  left.cpu.readReg64 .x0 = right.cpu.readReg64 .x0 ∧ left.cpu.pc = right.cpu.pc ∧
  (left.cpu.readReg64 .x0 = 0#64 →
    left.outputBase = right.outputBase ∧
    left.cpu.mem.read64 (left.outputBase + 8#64) = right.cpu.mem.read64 (right.outputBase + 8#64) ∧
    left.cpu.mem.read64 (left.outputBase + 16#64) = right.cpu.mem.read64 (right.outputBase + 16#64) ∧
    ∀ index < (left.cpu.mem.read64 (left.outputBase + 16#64)).toNat,
      left.cpu.mem.read8 (left.outputBase + 24#64 + BitVec.ofNat 64 index) =
        right.cpu.mem.read8 (right.outputBase + 24#64 + BitVec.ofNat 64 index))

def expected : SnappyProofs.CoreContract Invocation (List Access) where
  entry := Entry
  runs := Runs
  bound := fun s => 137 + (6 * s.capacity + 500) * s.bytes.size
  reference := fun s f => ReferenceAt s f.cpu
  footprint := Footprint
  abi := ABI
  effects := PlatformEffects
  publicEq := PublicEq
  protectedEq := ProtectedEq
  sameOutcome := OutcomeEq

end Snappy.Uncompress.ARM64
