import SnappyProofs.FrameUncompress.RISCV64Entry
import SnappyProofs.UncompressBlock.RISCV64Expected
import SnappyReference.Frame

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Access Event Region)
open Snappy.UncompressBlock.RISCV64 (PreservedRegister)

def rawWord (m : RegisterMachine) (address : Addr) : Addr :=
  let byte (i : Nat) := (m.mem.get? (address + BitVec.ofNat 64 i).toNat).getD 0
  byte 7 ++ byte 6 ++ byte 5 ++ byte 4 ++ byte 3 ++ byte 2 ++ byte 1 ++ byte 0

def ReferenceAt (start finish : Invocation) : Prop :=
  let p := start.place
  rawWord finish.machine p.output = rawWord start.machine p.output ∧
  match SnappyReference.frameUncompress p.bytes p.length p.capacity with
  | .ok (bytes, used) => readGpr finish.machine 10 = some 0#64 ∧ bytes.size = p.length ∧
    rawWord finish.machine p.consumed = BitVec.ofNat 64 used ∧
    rawWord finish.machine (p.output + 8#64) = 24#64 ∧
    rawWord finish.machine (p.output + 16#64) = BitVec.ofNat 64 p.length ∧
    ∀ i (inRange : i < bytes.size),
      finish.machine.mem.get? (p.output + 24#64 + BitVec.ofNat 64 i).toNat = some (bytes[i]'inRange).toBitVec
  | .error why => readGpr finish.machine 10 = some (BitVec.ofNat 64 why.status)

def AccessByte (operation : Access) (address : Addr) : Prop :=
  ∃ offset < operation.size, address = operation.address + BitVec.ofNat 64 offset

def Granted (p : Placement) (earlier : List Event) (operation : Access) : Prop :=
  ∀ address, AccessByte operation address →
    match operation.kind with
    | .fetch => Within p.executable address 1
    | .write => Within p.mutable address 1
    | .read => Within p.borrowed address 1 ∨ (⟨p.output, 8⟩ : Region).contains address 1 ∨
      (p.frame.contains address 1 ∨ p.outputBytes.contains address 1) ∧
      ∃ row ∈ earlier, ∃ written ∈ row, written.kind = .write ∧ AccessByte written address

def AllowedForeign (p : Placement) (operation : Access) : Prop :=
  ∀ address, AccessByte operation address → ¬Within p.mutable address 1 ∧
    (operation.kind = .write → ¬Within (p.executable ++ p.borrowed) address 1)

def Conflict (a b : Access) : Prop :=
  ∃ address, AccessByte a address ∧ AccessByte b address ∧ (a.kind = .write ∨ b.kind = .write)

def Footprint (start finish : Invocation) (trace : List Event) : Prop :=
  (∀ earlier row later, trace = earlier ++ row :: later → ∀ operation ∈ row, Granted start.place earlier operation ∧
    ∀ other, AllowedForeign start.place other → ¬Conflict operation other) ∧
  ∀ a, ¬Within start.place.mutable a 1 → finish.machine.mem.get? a.toNat = start.machine.mem.get? a.toNat

def ABI (start finish : Invocation) : Prop :=
  readGpr finish.machine 1 = some (start.view.reg 1) ∧
    ∀ r, PreservedRegister r → readGpr finish.machine r = some (start.view.reg r)

def Effects (start finish : Invocation) : Prop :=
  SystemRegistersAgree start.machine finish.machine

structure PublicEq (left right : Invocation) : Prop where
  placement : left.place = right.place
  returnPC : left.view.reg 1 = right.view.reg 1

def OutcomeEq (left right : Invocation) : Prop :=
  readGpr left.machine 10 = readGpr right.machine 10 ∧ left.machine.regs.get? .PC = right.machine.regs.get? .PC ∧
  (readGpr left.machine 10 = some 0#64 →
    rawWord left.machine left.place.consumed = rawWord right.machine right.place.consumed ∧
    rawWord left.machine (left.place.output + 8#64) = rawWord right.machine (right.place.output + 8#64) ∧
    rawWord left.machine (left.place.output + 16#64) = rawWord right.machine (right.place.output + 16#64) ∧
    ∀ i < left.place.length,
      left.machine.mem.get? (left.place.output + 24#64 + BitVec.ofNat 64 i).toNat =
      right.machine.mem.get? (right.place.output + 24#64 + BitVec.ofNat 64 i).toNat)

def expected : SnappyProofs.CoreContract Invocation (List Event) where
  entry := Entry
  runs := Runs
  bound start := 78 + (7 * start.place.bytes.size + 7 * start.place.length + 850) * start.place.bytes.size + 18 * start.place.length
  reference := ReferenceAt
  footprint := Footprint
  abi := ABI
  effects := Effects
  publicEq := PublicEq
  protectedEq := PublicEq
  sameOutcome := OutcomeEq

end Snappy.FrameUncompress.RISCV64
