import SnappyProofs.GetUncompressedLength.ARM64Trace

namespace Snappy.GetUncompressedLength.ARM64

open Arm64 SnappyProofs
open Snappy.ReadLength.ARM64 (Access Event Region)

structure Placement where
  code : Addr
  header : Region
  payload : Region
  output : Region
  stack : Region
  bytes : List UInt8
  deriving DecidableEq

def Placement.wrapperCode (p : Placement) : Region := ⟨p.code, 100⟩
def Placement.readerCode (p : Placement) : Region := ⟨p.code + readerDelta, 96⟩

structure Invocation where
  place : Placement
  cpu : State

/-- The wrapper borrows the header and payload, and owns its private stack
and the output word for the duration of the call. -/
structure Entry (start : Invocation) : Prop where
  stackPlacement : start.place.stack = ⟨stackBase start.cpu, 128⟩
  valid : ∀ region ∈ [start.place.wrapperCode, start.place.readerCode, start.place.header,
    start.place.payload, start.place.output, start.place.stack], region.valid
  headerSize : 24 ≤ start.place.header.size
  payloadSize : start.place.bytes.length ≤ start.place.payload.size
  outputSize : 8 ≤ start.place.output.size
  headerArg : start.cpu.readReg64 .x0 = start.place.header.base
  outputArg : start.cpu.readReg64 .x1 = start.place.output.base
  headerAlign : start.place.header.base.toNat % 8 = 0
  outputAlign : start.place.output.base.toNat % 8 = 0
  stackAlign : start.cpu.sp.toNat % 16 = 0
  stackLowerBound : 128 ≤ start.cpu.sp.toNat
  stackReadable : StackReadable start.cpu.mem start.place.stack.base
  stackWritable : StackWritable start.cpu.mem start.place.stack.base
  offsetsReadable : start.cpu.mem.canRead (start.place.header.base + 8#64) 8 = true ∧
    start.cpu.mem.canRead (start.place.header.base + 16#64) 8 = true
  outputWritable : start.cpu.mem.canWrite start.place.output.base 8 = true
  payloadOffset : start.place.header.base + start.cpu.mem.read64 (start.place.header.base + 8#64) =
    start.place.payload.base
  count : (start.cpu.mem.read64 (start.place.header.base + 16#64)).toNat = start.place.bytes.length
  payloadReadable : ∀ i b, start.place.bytes[i]? = some b →
    let address := start.place.payload.base + BitVec.ofNat 64 i
    start.cpu.mem.canRead address 1 = true ∧ start.cpu.mem.read8 address = b.toBitVec
  stackSeparate : ∀ region ∈ [start.place.wrapperCode, start.place.readerCode, start.place.header,
    start.place.payload, start.place.output], start.place.stack.disjoint region
  outputSeparate : ∀ region ∈ [start.place.wrapperCode, start.place.readerCode, start.place.header,
    start.place.payload], start.place.output.disjoint region
  wrapperImage : HasImage start.place.code start.cpu.mem
  readerImage : Snappy.ReadLength.ARM64.HasImage start.place.readerCode.base start.cpu.mem
  pc : start.cpu.pc = start.place.code
  running : start.cpu.status = .Running
  returnOutside : ∀ site : ProgramSite, (site.observe start.place.code start.cpu).pc ≠ start.cpu.readReg64 .lr

def Runs (start finish : Invocation) (steps : Nat) (trace : List Event) : Prop :=
  finish.place = start.place ∧ trace.length = steps ∧ finish.cpu.status = .Running ∧
    CompletedTrace start.place.code (start.cpu.readReg64 .lr) trace start.cpu finish.cpu

def ReferencePost (start finish : Invocation) : Prop :=
  match SnappyReference.getUncompressedLength ⟨start.place.bytes.toArray⟩ with
  | .ok n => finish.cpu.readReg64 .x0 = 0#64 ∧
      finish.cpu.mem.read64 start.place.output.base = BitVec.ofNat 64 n
  | .error _ => finish.cpu.readReg64 .x0 = 2#64 ∧
      ∀ address, start.place.output.contains ⟨address, 1⟩ →
        finish.cpu.mem.cells address = start.cpu.mem.cells address

def Footprint (start finish : Invocation) (trace : List Event) : Prop :=
  let p := start.place
  (∀ event ∈ trace,
    (p.wrapperCode.contains ⟨event.pc, 4⟩ ∨ p.readerCode.contains ⟨event.pc, 4⟩) ∧
    (∀ read ∈ event.reads, p.header.contains read ∨ p.payload.contains read ∨ p.stack.contains read) ∧
    (∀ write ∈ event.writes, p.output.contains write ∨ p.stack.contains write)) ∧
  ∀ address, ¬p.output.contains ⟨address, 1⟩ → ¬p.stack.contains ⟨address, 1⟩ →
    finish.cpu.mem.cells address = start.cpu.mem.cells address

def ABI (start finish : Invocation) : Prop :=
  finish.cpu.pc = start.cpu.readReg64 .lr ∧ finish.cpu.sp = start.cpu.sp ∧
  (∀ index : Fin stackRegisters.length,
    finish.cpu.readReg64 stackRegisters[index] = start.cpu.readReg64 stackRegisters[index]) ∧
  finish.cpu.vregs = start.cpu.vregs

def Effects (start finish : Invocation) : Prop :=
  finish.cpu.fs = start.cpu.fs ∧ finish.cpu.trace = start.cpu.trace ∧ finish.cpu.oracleIdx = start.cpu.oracleIdx

def PublicEq (a b : Invocation) : Prop :=
  a.place.code = b.place.code ∧ a.place.header = b.place.header ∧ a.place.payload = b.place.payload ∧
  a.place.output = b.place.output ∧ a.place.stack = b.place.stack ∧ a.place.bytes.length = b.place.bytes.length ∧
  a.place.bytes.take 5 = b.place.bytes.take 5 ∧ a.cpu.sp = b.cpu.sp ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

def OutcomeEq (a b : Invocation) : Prop :=
  a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0 ∧ a.cpu.pc = b.cpu.pc ∧
    (a.cpu.readReg64 .x0 = 0#64 → a.cpu.mem.read64 a.place.output.base = b.cpu.mem.read64 b.place.output.base)

def contract : CoreContract Invocation (List Event) where
  entry := Entry
  runs := Runs
  bound := fun _ => 107
  reference := ReferencePost
  footprint := Footprint
  abi := ABI
  effects := Effects
  publicEq := PublicEq
  protectedEq := PublicEq
  sameOutcome := OutcomeEq

end Snappy.GetUncompressedLength.ARM64
