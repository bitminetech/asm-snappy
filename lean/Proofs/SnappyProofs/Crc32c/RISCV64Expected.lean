import SnappyProofs.Baseline
import SnappyProofs.Crc32c.RISCV64Footprint
import SnappyProofs.Crc32c.RISCV64Public

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

structure Grants where
  read : Addr → Prop
  write : Addr → Prop
  execute : Addr → Prop

/-- Proof witnesses for the caller's CPU view and RAM, with independently
granted source extent and destination. Only the actual Sail machine retires. -/
structure Invocation where
  machine : RegisterMachine
  cpu : CPU
  memory : Memory
  grants : Grants
  payload : Addr
  extent : Nat
  output : Addr

structure Entry (s : Invocation) : Prop where
  data : ∃ bytes, CallInput s.machine s.memory s.cpu bytes
  source : payloadStart s.memory s.cpu = s.payload
  fits : (payloadCount s.memory s.cpu).toNat ≤ s.extent
  dest : s.cpu.reg 11 = s.output
  payloadNoWrap : s.payload.toNat + s.extent ≤ 2^64
  descriptorAligned : (s.cpu.reg 10).toNat % 8 = 0
  descriptorNoWrap : (s.cpu.reg 10).toNat + 16 ≤ 2^64
  outputAligned : s.output.toNat % 8 = 0
  outputNoWrap : s.output.toNat + 8 ≤ 2^64
  codeAligned : s.cpu.pc.toNat % 4 = 0
  linkOutside : ¬ ImageByte s.cpu.pc (s.cpu.reg 1)
  codeAndTableNoWrap : s.cpu.pc.toNat + tableOffset + 1024 ≤ 2^64
  execute : ∀ address, ImageByte s.cpu.pc address → s.grants.execute address
  descriptor : ∀ address, Region (s.cpu.reg 10) 16 address → s.grants.read address
  input : ∀ address, Region s.payload s.extent address → s.grants.read address
  table : ∀ address, Region (tableStart s.cpu) 1024 address → s.grants.read address
  result : ∀ address, Region s.output 8 address → s.grants.write address
  independent : ∀ address, s.grants.write address → ¬s.grants.read address ∧ ¬s.grants.execute address

def Runs (s final : Invocation) (steps : Nat) (trace : List Event) : Prop :=
  final = {s with machine := final.machine} ∧ ∃ path,
    Complete s.cpu.pc s.machine final.machine path ∧
    steps = path.length ∧ trace = events s.cpu.pc s.machine path

def Reference (s final : Invocation) : Prop :=
  readGpr final.machine 10 = some 0 ∧
  ∀ bytes, CallInput s.machine s.memory s.cpu bytes →
    final.machine.mem = (putByteList s.machine (storeBytes (n := 8) s.output (maskedOutput bytes))).mem

def DisjointAccess (a b : Addr × Nat) : Prop :=
  ∀ i < a.2, ∀ j < b.2, a.1 + BitVec.ofNat 64 i ≠ b.1 + BitVec.ofNat 64 j

def ForeignRead (s : Invocation) (access : Addr × Nat) : Prop :=
  Within (fun address => ¬s.grants.write address) access

def ForeignWrite (s : Invocation) (access : Addr × Nat) : Prop :=
  Within (fun address => ¬s.grants.read address ∧ ¬s.grants.write address ∧ ¬s.grants.execute address) access

structure Footprint (s final : Invocation) (trace : List Event) : Prop where
  frame : ∀ address : Nat, (∀ i < 8, address ≠ s.output.toNat + i) →
    final.machine.mem.get? address = s.machine.mem.get? address
  fetch : ∀ event ∈ trace, ∀ access ∈ event.fetch, Within s.grants.execute access
  read : ∀ event ∈ trace, ∀ access ∈ event.reads, Within s.grants.read access
  write : ∀ event ∈ trace, ∀ access ∈ event.writes, Within s.grants.write access
  fetchIndependent : ∀ event ∈ trace, ∀ access ∈ event.fetch, ∀ other, ForeignWrite s other →
    DisjointAccess access other
  readIndependent : ∀ event ∈ trace, ∀ access ∈ event.reads, ∀ other, ForeignWrite s other →
    DisjointAccess access other
  writeIndependent : ∀ event ∈ trace, ∀ access ∈ event.writes, ∀ other, ForeignRead s other →
    DisjointAccess access other

def ABI (s final : Invocation) : Prop :=
  final.machine.regs.get? .PC = some (s.cpu.reg 1) ∧
  ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 10 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 16 →
    readGpr final.machine r = some (s.cpu.reg r)

structure ProtectedEq (left right : Invocation) : Prop where
  view : PublicEq left.memory right.memory left.cpu right.cpu
  grant : left.grants = right.grants
  registers : left.cpu.gprs = right.cpu.gprs
  environment : SystemRegistersAgree left.machine right.machine

def OutcomeEq (left right : Invocation) : Prop :=
  readGpr left.machine 10 = readGpr right.machine 10 ∧
  left.machine.regs.get? .PC = right.machine.regs.get? .PC ∧
  left.output = right.output ∧
  ∀ i < 8, left.machine.mem.get? (left.output.toNat + i) =
    right.machine.mem.get? (right.output.toNat + i)

def expected : SnappyProofs.CoreContract Invocation (List Event) where
  entry := Entry
  runs := Runs
  bound := fun s => 11 * (payloadCount s.memory s.cpu).toNat + 22
  reference := Reference
  footprint := Footprint
  abi := ABI
  effects := fun s final => SystemRegistersAgree s.machine final.machine
  publicEq := fun left right => PublicEq left.memory right.memory left.cpu right.cpu
  protectedEq := ProtectedEq
  sameOutcome := OutcomeEq

end Snappy.Crc32c.RISCV64
