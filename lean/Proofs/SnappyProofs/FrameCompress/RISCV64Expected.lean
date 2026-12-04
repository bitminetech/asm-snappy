import SnappyProofs.Baseline
import SnappyProofs.FrameCompress.RISCV64Invocation

noncomputable section

namespace Snappy.FrameCompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Access Event)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

abbrev rawImage := Snappy.CompressBlock.RISCV64.image

/-- A call stops at the first retirement that reaches the caller link. -/
inductive Complete (base link : Addr) : List Event → RegisterMachine → RegisterMachine → Prop where
  | last : Retires base event before after → after.regs.get? .PC = some link →
      Complete base link [event] before after
  | step : Retires base event before middle → middle.regs.get? .PC ≠ some link →
      Complete base link rest middle after → Complete base link (event :: rest) before after

def Runs (start finish : Invocation) (steps : Nat) (trace : List Event) : Prop :=
  finish.place = start.place ∧ steps = trace.length ∧
  Complete start.place.code (start.view.reg 1) trace start.machine finish.machine

def Refused (start : Invocation) : Prop :=
  start.place.scratchCapacity < 109272 ∨ start.place.outputCapacity < requiredCapacity start.place

def RawBytes (m : RegisterMachine) (address : Addr) (bytes : List UInt8) : Prop :=
  ∀ i b, bytes[i]? = some b → m.mem.get? ((address + BitVec.ofNat 64 i).toNat) = some b.toBitVec

def RawWord (m : RegisterMachine) (address word : Addr) : Prop :=
  ∀ i < 8, m.mem.get? ((address + BitVec.ofNat 64 i).toNat) = some ((word >>> (8 * i)).setWidth 8)

def UnchangedByte (start finish : RegisterMachine) (addr : Addr) : Prop :=
  finish.mem.get? addr.toNat = start.mem.get? addr.toNat

def Reference (start finish : Invocation) : Prop :=
  (∀ i < 8, UnchangedByte start.machine finish.machine (start.place.output.base + BitVec.ofNat 64 i)) ∧
  ((Refused start ∧ readGpr finish.machine 10 = some 1) ∨
    (¬Refused start ∧ readGpr finish.machine 10 = some 0 ∧ ∃ framed : List UInt8,
      24 + framed.length ≤ start.place.outputCapacity ∧
      SnappyReference.frameEncoding start.place.bytes.toByteArray framed.toByteArray ∧
      RawWord finish.machine (start.place.output.base + 8) 24 ∧
      RawWord finish.machine (start.place.output.base + 16) (BitVec.ofNat 64 framed.length) ∧
      RawBytes finish.machine start.place.outputPayload.base framed))

def ABI (start finish : Invocation) : Prop :=
  finish.machine.regs.get? .PC = some (start.view.reg 1) ∧
    ∀ reg, Encoder.Preserved reg → readGpr finish.machine reg = some (start.view.reg reg)

def AccessWithin (start : Invocation) (access : Access) : Prop :=
  match access.kind with
  | .fetch => ∃ code ∈ start.place.executable rawImage, code.contains access.address access.size
  | .read => Readable start.place access.address access.size
  | .write => Writable start.place access.address access.size

def Covers (access : Access) (address : Addr) : Prop :=
  ∃ i < access.size, address = access.address + BitVec.ofNat 64 i

def Concurrent (start : Invocation) (access : Access) : Prop :=
  ∀ address, Covers access address → ¬Writable start.place address 1 ∧
    (access.kind = .write → ¬Borrowed start.place address 1 ∧
      ∀ code ∈ start.place.executable rawImage, ¬code.contains address 1)

def Footprint (start finish : Invocation) (trace : List Event) : Prop :=
  (∀ address, ¬Writable start.place address 1 → UnchangedByte start.machine finish.machine address) ∧
  (∀ event ∈ trace, ∀ access ∈ event, AccessWithin start access) ∧
  OwnsEvents (fun a => Borrowed start.place a 1) [] trace ∧
  (Refused start → ∀ address, ¬start.place.fullStack.contains address 1 →
    UnchangedByte start.machine finish.machine address) ∧
  (∀ event ∈ trace, ∀ access ∈ event, ∀ external, Concurrent start external →
    ¬∃ address, Covers access address ∧ Covers external address ∧
      (access.kind = .write ∨ external.kind = .write))

/-- Source values and extent geometry are public because match selection uses
the source contents. Prior output, scratch, and callee-private stack are free. -/
def PublicEq (left right : Invocation) : Prop :=
  left.place = right.place ∧ left.view.reg 1 = right.view.reg 1

def SameOutcome (left right : Invocation) : Prop :=
  readGpr left.machine 10 = readGpr right.machine 10 ∧
  left.machine.regs.get? .PC = right.machine.regs.get? .PC ∧
  (readGpr left.machine 10 = some 0 → ∃ framed : List UInt8,
      RawWord left.machine (left.place.output.base + 16) (BitVec.ofNat 64 framed.length) ∧
      RawWord right.machine (right.place.output.base + 16) (BitVec.ofNat 64 framed.length) ∧
      RawBytes left.machine left.place.outputPayload.base framed ∧ RawBytes right.machine right.place.outputPayload.base framed)

def instructionBound (start : Invocation) : Nat :=
  80 + (start.place.bytes.length / 65536 + 1) * (160 + 20 * 65536 + Encoder.retirementBound 65536)

def expected : SnappyProofs.CoreContract Invocation (List Event) where
  entry := Entry rawImage
  runs := Runs
  bound := instructionBound
  reference := Reference
  footprint := Footprint
  abi := ABI
  effects := fun start finish => SystemRegistersAgree start.machine finish.machine
  publicEq := PublicEq
  protectedEq := PublicEq
  sameOutcome := SameOutcome

end Snappy.FrameCompress.RISCV64
