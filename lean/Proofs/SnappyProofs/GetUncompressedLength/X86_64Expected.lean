import SnappyProofs.GetUncompressedLength.X86_64Image

namespace Snappy.GetUncompressedLength.X86_64

open X86 SnappyProofs
open Snappy.ReadLength.X86_64 (Access Grants Region)

structure Placement where
  code : Val
  header : Region
  payload : Region
  output : Region
  stack : Region
  bytes : List UInt8
  deriving DecidableEq

def readerDelta : Val := 0xfffffffffffff910#64
def Placement.wrapperCode (p : Placement) : Region := ⟨p.code, 60⟩
def Placement.readerCode (p : Placement) : Region := ⟨p.code + readerDelta, 79⟩
def Placement.stackAt (p : Placement) (offset : Nat) : Val := p.stack.base + BitVec.ofNat 64 offset

structure Invocation where
  place : Placement
  grants : Grants
  cpu : Cpu

def returnAddress (start : Invocation) : Val := start.cpu.mem.readSize .q (start.place.stackAt 48)

/-- The caller provides the mapped code and two typed arguments, plus the
56-byte stack extent including both return words. The callable leaf uses no
external environment action. -/
structure Entry (start : Invocation) : Prop where
  stackSize : start.place.stack.size = 56
  valid : ∀ r ∈ [start.place.wrapperCode, start.place.readerCode, start.place.header,
    start.place.payload, start.place.output, start.place.stack], r.valid
  headerSize : 24 ≤ start.place.header.size
  payloadSize : start.place.bytes.length ≤ start.place.payload.size
  outputSize : 8 ≤ start.place.output.size
  codeSeparate : start.place.wrapperCode.disjoint start.place.readerCode
  stackSeparate : ∀ r ∈ [start.place.wrapperCode, start.place.readerCode, start.place.header,
    start.place.payload, start.place.output], start.place.stack.disjoint r
  outputSeparate : ∀ r ∈ [start.place.wrapperCode, start.place.readerCode, start.place.header,
    start.place.payload], start.place.output.disjoint r
  codeGrant : start.grants.execute start.place.wrapperCode ∧ start.grants.execute start.place.readerCode
  headerGrant : start.grants.read start.place.header
  payloadGrant : start.grants.read start.place.payload
  outputGrant : start.grants.exclusiveWrite start.place.output
  stackGrant : start.grants.read start.place.stack ∧ start.grants.exclusiveWrite start.place.stack
  readSubregion : ∀ r, start.place.stack.contains r.base r.size → start.grants.read r
  writeSubregion : ∀ r, start.place.stack.contains r.base r.size → start.grants.exclusiveWrite r
  headerArg : start.cpu.regs.rdi = start.place.header.base
  outputArg : start.cpu.regs.rsi = start.place.output.base
  headerAlign : start.place.header.base.toNat % 8 = 0
  outputAlign : start.place.output.base.toNat % 8 = 0
  stackArg : start.cpu.regs.rsp = start.place.stackAt 48
  stackAlign : start.place.stack.base.toNat % 16 = 8
  stackTop : start.place.stack.base.toNat + 56 < 2 ^ 64
  payloadOffset : start.place.header.base + start.cpu.mem.readSize .q (start.place.header.base + 8#64) =
    start.place.payload.base
  count : (start.cpu.mem.readSize .q (start.place.header.base + 16#64)).toNat = start.place.bytes.length
  bytes : ∀ i b, start.place.bytes[i]? = some b →
    start.cpu.mem.read (start.place.payload.base + BitVec.ofNat 64 i) = b.toBitVec
  wrapperImage : WrapperImage start.place.code start.cpu.mem
  readerImage : Snappy.ReadLength.X86_64.ImageLoaded start.place.readerCode.base start.cpu.mem
  pc : start.cpu.rip = start.place.code
  running : start.cpu.ms = none
  direction : start.cpu.flags.df = false
  returnCanonical : canonical (returnAddress start) = true
  returnOutside : ¬start.place.wrapperCode.contains (returnAddress start) 1 ∧
    ¬start.place.readerCode.contains (returnAddress start) 1

def Runs (start finish : Invocation) (steps : Nat) (trace : List (List Access)) : Prop :=
  finish.place = start.place ∧ finish.grants = start.grants ∧ trace.length = steps ∧
    finish.cpu.rip = returnAddress start ∧ finish.cpu.ms = none ∧
    Path start.place.code start.place.readerCode.base trace start.cpu finish.cpu

def ReferencePost (start finish : Invocation) : Prop :=
  match SnappyReference.getUncompressedLength ⟨start.place.bytes.toArray⟩ with
  | .ok n => finish.cpu.regs.rax = 0#64 ∧ finish.cpu.mem.readSize .q start.place.output.base = BitVec.ofNat 64 n
  | .error _ => finish.cpu.regs.rax = 2#64 ∧
      ∀ address, start.place.output.contains address 1 → finish.cpu.mem.read address = start.cpu.mem.read address

def permitted (p : Placement) (access : Access) : Prop :=
  let inside (r : Region) := r.contains access.address access.width
  match access.kind with
  | .fetch => inside p.wrapperCode ∨ inside p.readerCode
  | .read => inside p.header ∨ inside p.payload ∨ inside p.stack
  | .write => inside p.output ∨ inside p.stack

def Footprint (start finish : Invocation) (trace : List (List Access)) : Prop :=
  (∀ row ∈ trace, ∀ access ∈ row, permitted start.place access) ∧
  ∀ address, ¬start.place.output.contains address 1 → ¬start.place.stack.contains address 1 →
    finish.cpu.mem.read address = start.cpu.mem.read address

def ABI (start finish : Invocation) : Prop :=
  finish.cpu.rip = returnAddress start ∧ finish.cpu.regs.rsp = start.cpu.regs.rsp + 8#64 ∧
  finish.cpu.regs.rbx = start.cpu.regs.rbx ∧ finish.cpu.regs.rbp = start.cpu.regs.rbp ∧
  finish.cpu.regs.r12 = start.cpu.regs.r12 ∧ finish.cpu.regs.r13 = start.cpu.regs.r13 ∧
  finish.cpu.regs.r14 = start.cpu.regs.r14 ∧ finish.cpu.regs.r15 = start.cpu.regs.r15 ∧
  finish.cpu.flags.df = start.cpu.flags.df

def Effects (start finish : Invocation) : Prop :=
  finish.grants = start.grants ∧ finish.cpu.xmm = start.cpu.xmm ∧ finish.cpu.mmx = start.cpu.mmx ∧
  finish.cpu.mxcsr = start.cpu.mxcsr ∧ finish.cpu.fsBase = start.cpu.fsBase ∧ finish.cpu.gsBase = start.cpu.gsBase

def PublicEq (a b : Invocation) : Prop :=
  a.place.code = b.place.code ∧ a.place.header = b.place.header ∧ a.place.payload = b.place.payload ∧
  a.place.output = b.place.output ∧ a.place.stack = b.place.stack ∧ a.place.bytes.length = b.place.bytes.length ∧
  a.place.bytes.take 5 = b.place.bytes.take 5 ∧ returnAddress a = returnAddress b

def OutcomeEq (a b : Invocation) : Prop :=
  a.cpu.regs.rax = b.cpu.regs.rax ∧ a.cpu.rip = b.cpu.rip ∧
  (a.cpu.regs.rax = 0#64 → a.cpu.mem.readSize .q a.place.output.base = b.cpu.mem.readSize .q b.place.output.base)

def contract : CoreContract Invocation (List (List Access)) where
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

end Snappy.GetUncompressedLength.X86_64
