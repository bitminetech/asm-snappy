import SnappyProofs.Baseline
import SnappyProofs.CompressSize.X86_64Expected
import SnappyProofs.Crc32c.X86_64Footprint
import SnappyProofs.Crc32c.X86_64Public

namespace Snappy.Crc32c.X86_64

open X86

abbrev Grants := Snappy.CompressSize.X86_64.Grants

/-- The caller supplies the readable payload extent and the separate result
slot, independently of the span fields read by the routine. -/
structure Invocation where
  cpu : Cpu
  grants : Grants
  payloadStart : Val
  payloadExtent : Nat
  output : Val

structure Entry (s : Invocation) : Prop where
  input : ∃ bytes, CallInput s.cpu bytes
  spanStart : startWord s.cpu = s.payloadStart
  spanFits : (lengthWord s.cpu).toNat ≤ s.payloadExtent
  resultAddress : s.cpu.regs.rsi = s.output
  descriptorAligned : s.cpu.regs.rdi.toNat % 8 = 0
  resultAligned : s.output.toNat % 8 = 0
  stackAligned : s.cpu.regs.rsp.toNat % 16 = 8
  directionClear : s.cpu.flags.df = false
  inputNoWrap : s.payloadStart.toNat + s.payloadExtent ≤ 2^64
  codeNoWrap : s.cpu.rip.toNat + tableOffset + 1024 ≤ 2^64
  descriptorNoWrap : s.cpu.regs.rdi.toNat + 16 ≤ 2^64
  stackNoWrap : s.cpu.regs.rsp.toNat + 8 ≤ 2^64
  resultNoWrap : s.output.toNat + 8 ≤ 2^64
  code : ∀ addr, codeByte s.cpu addr → s.grants.execute addr
  table : ∀ addr, tableByte s.cpu addr → s.grants.read addr
  descriptor : ∀ addr, descriptorByte s.cpu addr → s.grants.read addr
  payload : ∀ addr, Region s.payloadStart s.payloadExtent addr → s.grants.read addr
  stack : ∀ addr, stackByte s.cpu addr → s.grants.read addr
  result : ∀ addr, Region s.output 8 addr → s.grants.write addr
  separate : ∀ addr, s.grants.write addr → ¬s.grants.read addr ∧ ¬s.grants.execute addr

def Runs (s final : Invocation) (steps : Nat) (trace : List Event) : Prop :=
  final = { s with cpu := final.cpu } ∧ steps = trace.length ∧ Run s.cpu.rip trace s.cpu final.cpu

def Reference (s final : Invocation) : Prop :=
  final.cpu.regs.rax = 0 ∧
    ∀ bytes, CallInput s.cpu bytes →
      final.cpu.mem = s.cpu.mem.writeSize .q s.output
        ((EthLib.Networking.Snappy.maskedCrc bytes).toBitVec.setWidth 64)

def WithinForeignRead (s : Invocation) (a : Access) : Prop :=
  Within (fun addr => ¬s.grants.write addr) a

def WithinForeignWrite (s : Invocation) (a : Access) : Prop :=
  Within (fun addr => ¬s.grants.read addr ∧ ¬s.grants.write addr ∧ ¬s.grants.execute addr) a

def DisjointAccess (a b : Access) : Prop :=
  ∀ addr, Region a.address a.width addr → ¬Region b.address b.width addr

structure Footprint (s final : Invocation) (trace : List Event) : Prop where
  frame : ∀ addr, ¬Region s.output 8 addr → final.cpu.mem.read addr = s.cpu.mem.read addr
  fetch : ∀ event ∈ trace, Within s.grants.execute event.fetch
  reads : ∀ event ∈ trace, ∀ access ∈ event.reads, Within s.grants.read access
  writes : ∀ event ∈ trace, ∀ access ∈ event.writes, Within s.grants.write access
  independentFetch : ∀ event ∈ trace, ∀ a, WithinForeignWrite s a → DisjointAccess event.fetch a
  independentReads : ∀ event ∈ trace, ∀ access ∈ event.reads, ∀ a, WithinForeignWrite s a →
    DisjointAccess access a
  independentWrites : ∀ event ∈ trace, ∀ access ∈ event.writes, ∀ a, WithinForeignRead s a →
    DisjointAccess access a

def ABI (s final : Invocation) : Prop :=
  callerView final.cpu = callerView s.cpu ∧ final.cpu.rip = returnAddress s.cpu ∧
    final.cpu.regs.rsp = s.cpu.regs.rsp + 8#64 ∧ final.cpu.ms = none

def Effects (s final : Invocation) : Prop :=
  final.cpu.oracle.bits = s.cpu.oracle.bits ∧
    final.cpu.oracle.cursor = s.cpu.oracle.cursor + 6 * (lengthWord s.cpu).toNat + 2

/-- Public span bytes and the nonvolatile caller context agree, with arbitrary
old contents in the granted destination. -/
structure ProtectedEq (left right : Invocation) : Prop where
  view : PublicEq left.cpu right.cpu
  preserved : callerView left.cpu = callerView right.cpu
  grants : left.grants = right.grants

def OutcomeEq (left right : Invocation) : Prop :=
  left.cpu.regs.rax = right.cpu.regs.rax ∧ left.cpu.rip = right.cpu.rip ∧
    left.cpu.ms = right.cpu.ms ∧ left.cpu.regs.rsi = right.cpu.regs.rsi ∧
    ∀ i < 8, left.cpu.mem.read (left.cpu.regs.rsi + BitVec.ofNat 64 i) =
      right.cpu.mem.read (right.cpu.regs.rsi + BitVec.ofNat 64 i)

def expected : SnappyProofs.CoreContract Invocation (List Event) where
  entry := Entry
  runs := Runs
  bound := fun s => 10 * (lengthWord s.cpu).toNat + 13
  reference := Reference
  footprint := Footprint
  abi := ABI
  effects := Effects
  publicEq := fun left right => PublicEq left.cpu right.cpu
  protectedEq := ProtectedEq
  sameOutcome := OutcomeEq

end Snappy.Crc32c.X86_64
