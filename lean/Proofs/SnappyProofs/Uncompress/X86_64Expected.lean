import SnappyProofs.Uncompress.X86_64Invocation
import SnappyProofs.UncompressBlock.X86_64Expected
import SnappyProofs.Uncompress.ARM64Reference

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.UncompressBlock.X86_64 (ByteView eraseMemory)

def specification (start : Invocation) : Except SnappyReference.Refusal ByteArray :=
  SnappyReference.uncompress ⟨start.place.bytes.toArray⟩ start.place.capacity

def ReferenceAt (start : Invocation) (cpu : Cpu) : Prop :=
  cpu.mem.readSize .q start.place.output = start.cpu.mem.readSize .q start.place.output ∧
  match specification start with
  | .ok bytes => cpu.regs.rax = 0#64 ∧
      cpu.mem.readSize .q (start.place.output + 8#64) = 24#64 ∧
      cpu.mem.readSize .q (start.place.output + 16#64) = BitVec.ofNat 64 bytes.size ∧
      ByteView cpu.mem (start.place.output + 24#64) bytes
  | .error status => cpu.regs.rax = BitVec.ofNat 64 status.status

def AccessByte (access : Access) (address : Val) : Prop :=
  ∃ offset < access.width, address = access.address + BitVec.ofNat 64 offset

def Writable (start : Invocation) (address : Val) : Prop :=
  start.place.scratch.contains address 1 ∨ start.place.outputRegion.contains address 1

def WritableOutside (start : Invocation) (address : Val) : Prop := ¬ Writable start address

def Executable (start : Invocation) (address : Val) : Prop :=
  start.place.wrapperCode.contains address 1 ∨ start.place.readerCode.contains address 1 ∨
    start.place.decoderCode.contains address 1

def Readonly (start : Invocation) (address : Val) : Prop :=
  start.place.header.contains address 1 ∨ start.place.input.contains address 1 ∨
    (start.place.word 48).contains address 1

def Owned (start : Invocation) (previous : List (List Access)) (operation : Access) : Prop :=
  ∀ address, AccessByte operation address →
    match operation.kind with
    | .fetch => Executable start address
    | .write => Writable start address
    | .read => Readonly start address ∨ start.place.scratch.contains address 1 ∨
        (⟨start.place.output, 8⟩ : Snappy.ReadLength.X86_64.Region).contains address 1 ∨
        (start.place.outputRegion.contains address 1 ∧
          ∃ row ∈ previous, ∃ write ∈ row, write.kind = .write ∧ AccessByte write address)

def ForeignDisjoint (start : Invocation) (operation : Access) : Prop :=
  ∀ address, AccessByte operation address → ∀ other : Access, AccessByte other address →
    (∀ a, AccessByte other a →
      ¬Writable start a ∧ (other.kind = .write → ¬(Executable start a ∨ Readonly start a))) →
    operation.kind ≠ .write ∧ other.kind ≠ .write

def Footprint (start finish : Invocation) (trace : List (List Access)) : Prop :=
  (∀ previous group rest, trace = previous ++ group :: rest →
    ∀ access ∈ group, Owned start previous access ∧ ForeignDisjoint start access) ∧
  ∀ address, WritableOutside start address → finish.cpu.mem.read address = start.cpu.mem.read address

def ABI (start finish : Invocation) : Prop :=
  finish.cpu.rip = returnAddress start ∧ finish.cpu.regs.rsp = start.cpu.regs.rsp + 8#64 ∧
    finish.cpu.regs.rbx = start.cpu.regs.rbx ∧ finish.cpu.regs.rbp = start.cpu.regs.rbp ∧
    finish.cpu.regs.r12 = start.cpu.regs.r12 ∧ finish.cpu.regs.r13 = start.cpu.regs.r13 ∧
    finish.cpu.regs.r14 = start.cpu.regs.r14 ∧ finish.cpu.regs.r15 = start.cpu.regs.r15 ∧
    finish.cpu.flags.df = start.cpu.flags.df

def Effects (start finish : Invocation) : Prop :=
  finish.grants = start.grants ∧ finish.cpu.xmm = start.cpu.xmm ∧ finish.cpu.mmx = start.cpu.mmx ∧
    finish.cpu.mxcsr = start.cpu.mxcsr ∧ finish.cpu.fsBase = start.cpu.fsBase ∧ finish.cpu.gsBase = start.cpu.gsBase

def metadata (start : Invocation) : List Snappy.UncompressBlock.HeaderObservation :=
  match SnappyReference.readLength start.place.bytes with
  | none => []
  | some (n, consumed) =>
    let suffix := start.place.bytes.drop consumed
    if start.place.capacity < 24 + n then []
    else Snappy.UncompressBlock.encodingMetadata n suffix 0 suffix.length

structure PublicEq (left right : Invocation) : Prop where
  cpu : eraseMemory left.cpu = eraseMemory right.cpu
  code : left.place.code = right.place.code
  header : left.place.header = right.place.header
  input : left.place.input = right.place.input
  output : left.place.output = right.place.output
  capacity : left.place.capacity = right.place.capacity
  frame : left.place.frame = right.place.frame
  length : left.place.bytes.length = right.place.bytes.length
  preamble : left.place.bytes.take 5 = right.place.bytes.take 5
  link : returnAddress left = returnAddress right
  control : metadata left = metadata right

structure ProtectedEq (left right : Invocation) : Prop where
  publicFields : PublicEq left right
  bytes : left.place.bytes = right.place.bytes

def OutcomeEq (left right : Invocation) : Prop :=
  left.cpu.regs.rax = right.cpu.regs.rax ∧ left.cpu.rip = right.cpu.rip ∧
  (left.cpu.regs.rax = 0#64 →
    left.place.output = right.place.output ∧
    left.cpu.mem.readSize .q (left.place.output + 8#64) = right.cpu.mem.readSize .q (right.place.output + 8#64) ∧
    left.cpu.mem.readSize .q (left.place.output + 16#64) = right.cpu.mem.readSize .q (right.place.output + 16#64) ∧
    ∀ index < (left.cpu.mem.readSize .q (left.place.output + 16#64)).toNat,
      left.cpu.mem.read (left.place.output + 24#64 + BitVec.ofNat 64 index) =
        right.cpu.mem.read (right.place.output + 24#64 + BitVec.ofNat 64 index))

def expected : SnappyProofs.CoreContract Invocation (List (List Access)) where
  entry := Entry
  runs := Runs
  bound start := 143 + 556 * start.place.bytes.length
  reference start finish := ReferenceAt start finish.cpu
  footprint := Footprint
  abi := ABI
  effects := Effects
  publicEq := PublicEq
  protectedEq := ProtectedEq
  sameOutcome := OutcomeEq

end Snappy.Uncompress.X86_64
