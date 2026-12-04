import SnappyProofs.Baseline
import SnappyProofs.Compress.RISCV64ExecutionPath

noncomputable section

namespace Snappy.Compress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Access Region)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)
open EthLib.Networking.Snappy

def Invocation.withMachine (start : Invocation) (m : RegisterMachine) : Invocation :=
  {start with machine := m}

def Runs (raw : Encoder.Image) (start finish : Invocation) (steps : Nat) (trace : List Event) : Prop :=
  finish = start.withMachine finish.machine ∧
  finish.machine.regs.get? .PC = some (start.view.reg 1) ∧ trace.length = steps ∧
  Path raw start.place trace start.machine finish.machine

def refused (p : Placement) : Option SnappyReference.Refusal :=
  if maxUncompressedLength < p.bytes.length then some .tooLarge
  else if p.scratchCapacity < 32776 ∨ p.outputCapacity < requiredCapacity p then some .bufferTooSmall
  else none

def RawBytes (m : RegisterMachine) (address : Addr) (bytes : List UInt8) : Prop :=
  ∀ i b, bytes[i]? = some b → m.mem.get? ((address + BitVec.ofNat 64 i).toNat) = some b.toBitVec

def RawWord (m : RegisterMachine) (address word : Addr) : Prop :=
  ∀ i < 8, m.mem.get? ((address + BitVec.ofNat 64 i).toNat) = some ((word >>> (8 * i)).setWidth 8)

def UnchangedByte (start finish : RegisterMachine) (addr : Addr) : Prop :=
  finish.mem.get? addr.toNat = start.mem.get? addr.toNat

def UnchangedOutput (start finish : Invocation) : Prop :=
  ∀ a, start.place.output.contains a 1 → UnchangedByte start.machine finish.machine a

def Reference (start finish : Invocation) : Prop :=
  match refused start.place with
  | some refusal => readGpr finish.machine 10 = some (BitVec.ofNat 64 refusal.status) ∧ UnchangedOutput start finish
  | none => ∃ bytes : List UInt8,
      readGpr finish.machine 10 = some 0 ∧
      decompressToArray bytes = .ok start.place.bytes.toByteArray ∧
      bytes.length ≤ SnappyReference.blockBound start.place.bytes.length ∧
      24 + bytes.length ≤ start.place.outputCapacity ∧
      RawWord finish.machine (start.place.output.base + 8) 24 ∧
      RawWord finish.machine (start.place.output.base + 16) (BitVec.ofNat 64 bytes.length) ∧
      RawBytes finish.machine start.place.outputPayload.base bytes

def ABI (start finish : Invocation) : Prop :=
  finish.machine.regs.get? .PC = some (start.view.reg 1) ∧
    ∀ r, Encoder.Preserved r → readGpr finish.machine r = some (start.view.reg r)

def AccessWithin (raw : Encoder.Image) (start : Invocation) (a : Access) : Prop :=
  match a.kind with
  | .fetch => ∃ code ∈ start.place.executable raw, code.contains a.address a.size
  | .read => Readable start.place a.address a.size
  | .write => Writable start.place a.address a.size

def Access.covers (a : Access) (addr : Addr) : Prop := ∃ i < a.size, addr = a.address + BitVec.ofNat 64 i

def Concurrent (raw : Encoder.Image) (start : Invocation) (a : Access) : Prop :=
  ∀ addr, Access.covers a addr → ¬Writable start.place addr 1 ∧
    (a.kind = .write → ¬Borrowed start.place addr 1 ∧
      ∀ code ∈ start.place.executable raw, ¬code.contains addr 1)

def Footprint (raw : Encoder.Image) (start finish : Invocation) (trace : List Event) : Prop :=
  (∀ a, ¬Writable start.place a 1 → UnchangedByte start.machine finish.machine a) ∧
  (∀ i < 8, UnchangedByte start.machine finish.machine (start.place.output.base + BitVec.ofNat 64 i)) ∧
  (∀ event ∈ trace, ∀ access ∈ event, AccessWithin raw start access) ∧
  OwnsEvents (fun a => Borrowed start.place a 1) [] trace ∧
  (∀ event ∈ trace, ∀ access ∈ event, ∀ later, Concurrent raw start later →
    ¬∃ a, Access.covers access a ∧ Access.covers later a ∧ (access.kind = .write ∨ later.kind = .write))

def PublicEq (left right : Invocation) : Prop :=
  left.place = right.place ∧ left.view.reg 1 = right.view.reg 1

def SameOutcome (left right : Invocation) : Prop :=
  readGpr left.machine 10 = readGpr right.machine 10 ∧
  left.machine.regs.get? .PC = right.machine.regs.get? .PC ∧
  (readGpr left.machine 10 = some 0 →
    ∃ bytes : List UInt8,
      RawWord left.machine (left.place.output.base + 16) (BitVec.ofNat 64 bytes.length) ∧
      RawWord right.machine (right.place.output.base + 16) (BitVec.ofNat 64 bytes.length) ∧
      RawBytes left.machine left.place.outputPayload.base bytes ∧ RawBytes right.machine right.place.outputPayload.base bytes)

def instructionBound (start : Invocation) : Nat :=
  200 + (start.place.bytes.length / 65536 + 1) * (96 + Encoder.retirementBound 65536)

def expectedFor (raw : Encoder.Image) : SnappyProofs.CoreContract Invocation (List Event) where
  entry := Entry raw
  runs := Runs raw
  bound := instructionBound
  reference := Reference
  footprint := Footprint raw
  abi := ABI
  effects := fun start finish => SystemRegistersAgree start.machine finish.machine
  publicEq := PublicEq
  protectedEq := PublicEq
  sameOutcome := SameOutcome

end Snappy.Compress.RISCV64
