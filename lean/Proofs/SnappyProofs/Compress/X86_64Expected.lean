import SnappyProofs.Baseline
import SnappyProofs.Compress.X86_64Entry
import SnappyProofs.CompressBlock.X86_64ABI

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Extent bodyRetirementBound world)

def Runs (start finish : Invocation) (count : Nat) (trace : List Access) : Prop :=
  finish = {start with cpu := finish.cpu} ∧ finish.cpu.rip = start.place.caller ∧
    Path start.place.code start.cpu finish.cpu count trace

def refused (p : Placement) : Option SnappyReference.Refusal :=
  if p.input.size ≥ 2 ^ 32 then some .tooLarge
  else if p.scratchCapacity < 32776 ∨ p.outputCapacity < 24 + SnappyReference.blockBound p.input.size
  then some .bufferTooSmall
  else none

def outputCount (s : Invocation) : Nat :=
  (s.cpu.mem.readSize .q (s.place.target + 16#64)).toNat

def bytesAt (m : Mem) (address : Val) (count : Nat) : List UInt8 :=
  List.ofFn fun i : Fin count => UInt8.ofBitVec (m.read (address + BitVec.ofNat 64 i.val))

def outputBytes (s : Invocation) : List UInt8 :=
  bytesAt s.cpu.mem (s.place.target + 24#64) (outputCount s)

def Reference (start finish : Invocation) : Prop :=
  finish.cpu.mem.readSize .q start.place.target = start.cpu.mem.readSize .q start.place.target ∧
  match refused start.place with
  | some refusal => finish.cpu.regs.rax = BitVec.ofNat 64 refusal.status ∧
      ∀ a, start.place.output.contains a → finish.cpu.mem.read a = start.cpu.mem.read a
  | none =>
      finish.cpu.regs.rax = 0 ∧
      finish.cpu.mem.readSize .q (start.place.target + 8#64) = 24 ∧
      outputCount finish ≤ SnappyReference.blockBound start.place.input.size ∧
      24 + outputCount finish ≤ start.place.outputCapacity ∧
      EthLib.Networking.Snappy.decompressToArray (outputBytes finish) = .ok start.place.input

def FetchByte (s : Invocation) (a : Val) : Prop :=
  ∃ region ∈ s.place.codeRegions, region.contains a

def Borrowed (s : Invocation) (a : Val) : Prop :=
  s.place.inputHeader.contains a ∨ s.place.payload.contains a ∨ s.place.returnSlot.contains a ∨
    (⟨s.place.scratch, 8⟩ : Extent).contains a ∨ (⟨s.place.target, 8⟩ : Extent).contains a

def Writable (s : Invocation) (a : Val) : Prop :=
  s.place.stack.contains a ∨
    (⟨s.place.scratch + 8#64, 32768⟩ : Extent).contains a ∧ s.place.scratchCapacity ≥ 32776 ∨
    (⟨s.place.target + 8#64, s.place.outputCapacity - 8⟩ : Extent).contains a

def Access.covers (event : Access) (a : Val) : Prop :=
  match event with
  | .fetch address count | .read address count | .write address count =>
      (⟨address, count⟩ : Extent).contains a
  | .retire _ => False

def Access.isWrite : Access → Prop
  | .write .. => True
  | _ => False

def Granted (s : Invocation) (past : List Access) (event : Access) : Prop :=
  ∀ a, Access.covers event a →
    match event with
    | .fetch .. => FetchByte s a
    | .read .. => Borrowed s a ∨ (Writable s a ∧
        ∃ written ∈ past, Access.isWrite written ∧ Access.covers written a)
    | .write .. => Writable s a
    | .retire _ => False

def ConcurrentGrant (s : Invocation) (event : Access) : Prop :=
  ∀ a, Access.covers event a → ¬Writable s a ∧ (Access.isWrite event → ¬Borrowed s a ∧ ¬FetchByte s a)

def Footprint (start finish : Invocation) (trace : List Access) : Prop :=
  (∀ prior event suffix, trace = prior ++ event :: suffix → Granted start prior event) ∧
  (∀ a, ¬Writable start a → finish.cpu.mem.read a = start.cpu.mem.read a) ∧
  (∀ event ∈ trace, ∀ other, ConcurrentGrant start other →
    ¬∃ a, Access.covers event a ∧ Access.covers other a ∧ (Access.isWrite event ∨ Access.isWrite other))

def ABI (start finish : Invocation) : Prop :=
  finish.cpu.rip = start.place.caller ∧ finish.cpu.ms = none ∧
  finish.cpu.regs.rsp = start.cpu.regs.rsp + 8#64 ∧
  finish.cpu.regs.rbx = start.cpu.regs.rbx ∧ finish.cpu.regs.rbp = start.cpu.regs.rbp ∧
  finish.cpu.regs.r12 = start.cpu.regs.r12 ∧ finish.cpu.regs.r13 = start.cpu.regs.r13 ∧
  finish.cpu.regs.r14 = start.cpu.regs.r14 ∧ finish.cpu.regs.r15 = start.cpu.regs.r15

def PublicEq (left right : Invocation) : Prop := left.place = right.place

def SameOutcome (left right : Invocation) : Prop :=
  left.cpu.regs.rax = right.cpu.regs.rax ∧ left.cpu.rip = right.cpu.rip ∧
    (left.cpu.regs.rax = 0 → outputCount left = outputCount right ∧ outputBytes left = outputBytes right)

def instructionBound (start : Invocation) : Nat :=
  128 + (start.place.input.size / 65536 + 1) * (54 + bodyRetirementBound 65536)

def expected : SnappyProofs.CoreContract Invocation (List Access) where
  entry := Entry
  runs := Runs
  bound := instructionBound
  reference := Reference
  footprint := Footprint
  abi := ABI
  effects := fun start finish => finish.ram = start.ram ∧ world finish.cpu = world start.cpu
  publicEq := PublicEq
  protectedEq := PublicEq
  sameOutcome := SameOutcome

end Snappy.Compress.X86_64
