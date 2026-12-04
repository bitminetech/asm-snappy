import SnappyProofs.Uncompress.RISCV64PublicSpec
import SnappyProofs.UncompressBlock.RISCV64Ownership

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Access conflicts)

def reference (start : Invocation) : Except SnappyReference.Refusal ByteArray :=
  SnappyReference.uncompress ⟨start.place.bytes.toArray⟩ start.place.capacity

def Bound (start : Invocation) : Nat :=
  156 + start.place.bytes.length * (7 * start.place.bytes.length + 7 * start.place.capacity + 44)

def DirectRead (p : Placement) (address : Addr) (width : Nat) : Prop :=
  p.header.contains address width ∨ p.input.contains address width ∨
    p.stack.contains address width ∨ p.outputCapacity.contains address width

def BorrowedByte (p : Placement) (address : Addr) : Prop := DirectRead p address 1

def Granted (p : Placement) (a : Access) : Prop :=
  match a.kind with
  | .fetch => (wrapperCode p.code).contains a.address a.size ∨
    (readerCode p.code).contains a.address a.size ∨ (decoderCode p.code).contains a.address a.size
  | .read => Readable p a.address a.size
  | .write => Writable p a.address a.size

def Within (p : Placement) (trace : List Event) : Prop :=
  ∀ event ∈ trace, ∀ operation ∈ event, Granted p operation

def rawWord (m : RegisterMachine) (address : Addr) : Addr :=
  let byte (i : Nat) := (m.mem.get? (address + BitVec.ofNat 64 i).toNat).getD 0
  byte 7 ++ byte 6 ++ byte 5 ++ byte 4 ++ byte 3 ++ byte 2 ++ byte 1 ++ byte 0

def Returned (start finish : Invocation) : Prop :=
  rawWord finish.machine start.place.output = rawWord start.machine start.place.output ∧
  (match reference start with
  | .error code => readGpr finish.machine 10#5 = some (BitVec.ofNat 64 code.status)
  | .ok bytes => readGpr finish.machine 10#5 = some 0#64 ∧
    rawWord finish.machine (start.place.output + 8#64) = 24#64 ∧
    rawWord finish.machine (start.place.output + 16#64) = BitVec.ofNat 64 bytes.size ∧
    Snappy.UncompressBlock.RISCV64.RawOutput ⟨finish.machine, finish.view, finish.memory⟩ (start.place.destination bytes.size).base bytes)

def ABI (start finish : Invocation) : Prop :=
  finish.machine.regs.get? .PC = some (start.view.reg 1#5) ∧
    ∀ r : Reg, Snappy.UncompressBlock.RISCV64.PreservedRegister r → readGpr finish.machine r = some (start.view.reg r)

def ForeignAllowed (s : Invocation) (a : Access) : Prop :=
  ∀ i < a.size,
    let address := a.address + BitVec.ofNat 64 i
    ¬Writable s.place address 1 ∧
      (a.kind = .write → ¬Readable s.place address 1 ∧
        ¬(wrapperCode s.place.code).contains address 1 ∧
        ¬(readerCode s.place.code).contains address 1 ∧
        ¬(decoderCode s.place.code).contains address 1)

def Footprint (start finish : Invocation) (trace : List Event) : Prop :=
  Within start.place trace ∧
    Snappy.UncompressBlock.RISCV64.OwnsEvents (BorrowedByte start.place) [] trace ∧
    (∀ operation ∈ trace.flatten, ∀ other, ForeignAllowed start other → ¬conflicts operation other) ∧
    ∀ a, ¬Writable start.place a 1 → finish.machine.mem.get? a.toNat = start.machine.mem.get? a.toNat

def Effects (start finish : Invocation) : Prop :=
  SystemRegistersAgree start.machine finish.machine

def OutcomeEq (a b : Invocation) : Prop :=
  readGpr a.machine 10#5 = readGpr b.machine 10#5 ∧
    a.machine.regs.get? .PC = b.machine.regs.get? .PC ∧
    (readGpr a.machine 10#5 = some 0#64 →
      rawWord a.machine (a.place.output + 8#64) = rawWord b.machine (b.place.output + 8#64) ∧
      rawWord a.machine (a.place.output + 16#64) = rawWord b.machine (b.place.output + 16#64) ∧
      ∀ i < (rawWord a.machine (a.place.output + 16#64)).toNat,
        a.machine.mem.get? (a.place.output + 24#64 + BitVec.ofNat 64 i).toNat =
          b.machine.mem.get? (b.place.output + 24#64 + BitVec.ofNat 64 i).toNat)

def expected : SnappyProofs.CoreContract Invocation (List Event) where
  entry := Entry
  runs := Runs
  bound := Bound
  reference := Returned
  footprint := Footprint
  abi := ABI
  effects := Effects
  publicEq := PublicEq
  protectedEq := ProtectedEq
  sameOutcome := OutcomeEq

end Snappy.Uncompress.RISCV64
