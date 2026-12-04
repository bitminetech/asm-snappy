import SnappyProofs.Baseline
import SnappyProofs.FrameCompressSize.RISCV64Execution

noncomputable section

namespace Snappy.FrameCompressSize.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs
open SnappyProofs.RISCV64Scalar
open Snappy.CompressSize.RISCV64 (Site Site.offset Site.instruction CountLoadGrant DecodeProfile countWord)

/-- Linux RV64 LP64D leaf placement. Readable header extent is supplied
independently of its embedded count; the payload need not be mapped. -/
structure Placement where
  code : Addr
  header : Addr
  headerExtent : Nat
  output : Addr
  returnPC : Addr
  deriving DecidableEq

structure CallState where
  place : Placement
  cpu : CPU
  machine : RegisterMachine
  memory : Memory

def count (start : CallState) : Addr := countWord start.memory start.cpu

def observe (base : Addr) (site : Site) : Observation :=
  (base + BitVec.ofNat 64 site.offset, site.instruction)

/-- The caller and loader supply ordinary, exclusively granted RAM for the
output and preserve readable, executable RAM until the leaf returns. -/
structure CallEntry (s : CallState) : Prop where
  view : RegistersAgree s.machine s.cpu
  ram : RAMAgrees s.memory s.machine
  profile : DecodeProfile s.machine
  bare : BareMachine s.machine
  image : CallCode s.machine s.memory s.place.code
  pc : s.cpu.pc = s.place.code
  codeAligned : s.place.code.toNat % 4 = 0
  codeRange : s.place.code.toNat + 40 ≤ 2 ^ 64
  link : s.cpu.reg 1 = s.place.returnPC
  linkAligned : s.place.returnPC &&& ~~~(1 : Addr) = s.place.returnPC
  linkOutside : ∀ site ∈ instructionSites, (observe s.place.code site).1 ≠ s.place.returnPC
  headerArg : s.cpu.reg 10 = s.place.header
  headerAligned : s.place.header.toNat % 8 = 0
  headerExtent : 24 ≤ s.place.headerExtent
  headerRange : s.place.header.toNat + s.place.headerExtent ≤ 2 ^ 64
  outputArg : s.cpu.reg 11 = s.place.output
  outputAligned : s.place.output.toNat % 8 = 0
  outputRange : s.place.output.toNat + 8 ≤ 2 ^ 64
  headerDisjoint : s.place.header.toNat + s.place.headerExtent ≤ s.place.output.toNat ∨
    s.place.output.toNat + 8 ≤ s.place.header.toNat
  codeDisjoint : CodeOutputDisjoint s.place.code s.place.output
  headerLoad : CountLoadGrant s.machine s.cpu s.memory
  outputWrite : s.memory.canWrite s.place.output 8 = true
  storeGrant : ∀ m cpu, SystemRegistersAgree s.machine m → cpu.reg 11 = s.place.output → OutputGrant m cpu

/-- The observation list is any completed, actual Sail execution to the
caller continuation. -/
def Runs (start finish : CallState) (steps : Nat) (trace : List Observation) : Prop :=
  finish.place = start.place ∧ steps = trace.length ∧
    CompletedPath start.place.returnPC start.machine trace finish.machine

def ReferencePost (start finish : CallState) : Prop :=
  match SnappyReference.frameCompressSize (count start).toNat with
  | .ok size => readGpr finish.machine 10 = some 0#64 ∧
      finish.machine.mem = (writeSize start.machine start.place.output (BitVec.ofNat 64 size)).mem
  | .error _ => readGpr finish.machine 10 = some 3#64 ∧ finish.machine.mem = start.machine.mem

def Footprint (start finish : CallState) (trace : List Observation) : Prop :=
  (∀ event ∈ trace, ∃ site ∈ instructionSites, event = observe start.place.code site) ∧
  ∀ address, (∀ i < 8, address ≠ start.place.output.toNat + i) →
    finish.machine.mem.get? address = start.machine.mem.get? address

def ABI (start finish : CallState) : Prop :=
  finish.machine.regs.get? .PC = some start.place.returnPC ∧
  ∀ r : Reg, r ≠ 5#5 → r ≠ 10#5 → r ≠ 12#5 → readGpr finish.machine r = readGpr start.machine r

def Effects (start finish : CallState) : Prop := SystemRegistersAgree start.machine finish.machine

def PublicEq (a b : CallState) : Prop := a.place = b.place ∧ count a = count b

def OutcomeEq (a b : CallState) : Prop :=
  readGpr a.machine 10 = readGpr b.machine 10 ∧
  (readGpr a.machine 10 = some 0#64 → ∀ i : Fin 8,
    a.machine.mem.get? (a.place.output.toNat + i.val) = b.machine.mem.get? (b.place.output.toNat + i.val))

def contract : CoreContract CallState (List Observation) where
  entry := CallEntry
  runs := Runs
  bound := fun _ => 13
  reference := ReferencePost
  footprint := Footprint
  abi := ABI
  effects := Effects
  publicEq := PublicEq
  protectedEq := PublicEq
  sameOutcome := OutcomeEq

def expected : Prop := Equal contract

end Snappy.FrameCompressSize.RISCV64
