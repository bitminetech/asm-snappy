import SnappyProofs.Baseline
import SnappyProofs.RISCV64Path
import SnappyProofs.CompressSize.RISCV64Execution

noncomputable section

namespace Snappy.CompressSize.RISCV64

open LeanRV64D
open SnappyProofs.RISCV64Scalar

/-- Machine state and the caller-owned input view and extent. -/
abbrev Invocation := RegisterMachine × CPU × Memory × Nat

abbrev Invocation.machine (call : Invocation) := call.1
abbrev Invocation.cpu (call : Invocation) := call.2.1
abbrev Invocation.memory (call : Invocation) := call.2.2.1
abbrev Invocation.inputExtent (call : Invocation) := call.2.2.2

def Invocation.withMachine (call : Invocation) (machine : RegisterMachine) : Invocation :=
  ⟨machine, call.cpu, call.memory, call.inputExtent⟩

def InRange (base : Addr) (length : Nat) (address : Addr) : Prop :=
  ∃ i < length, address = base + BitVec.ofNat 64 i

def InputByte (call : Invocation) : Addr → Prop := InRange (call.cpu.reg 10) call.inputExtent
def OutputByte (call : Invocation) : Addr → Prop := InRange (outputAddress call.cpu) 8

structure InvocationEntry (call : Invocation) : Prop
    extends SizingEntry call.machine call.cpu call.memory where
  stackAligned : (call.cpu.reg 2).toNat % 16 = 0
  inputAligned : (call.cpu.reg 10).toNat % 8 = 0
  outputAligned : (outputAddress call.cpu).toNat % 8 = 0
  inputNoWrap : (call.cpu.reg 10).toNat + call.inputExtent ≤ 2 ^ 64
  outputNoWrap : (outputAddress call.cpu).toNat + 8 ≤ 2 ^ 64
  codeNoWrap : call.cpu.pc.toNat + 64 ≤ 2 ^ 64
  inputAccessible : call.memory.canRead (call.cpu.reg 10) call.inputExtent = true
  headerExtent : 24 ≤ (call.memory.read64 (call.cpu.reg 10)).toNat
  headerAccessible : (call.memory.read64 (call.cpu.reg 10)).toNat ≤ call.inputExtent
  offsetAfterHeader : 24 ≤ (call.memory.read64 (call.cpu.reg 10 + 8#64)).toNat
  offsetAligned : (call.memory.read64 (call.cpu.reg 10 + 8#64)).toNat % 8 = 0
  payloadFits : (call.memory.read64 (call.cpu.reg 10 + 8#64)).toNat +
    (countWord call.memory call.cpu).toNat ≤ (call.memory.read64 (call.cpu.reg 10)).toNat
  inputSeparate : ∀ address, InputByte call address → ¬OutputByte call address
  returnOutside : ¬ImageByte call.cpu.pc (call.cpu.reg 1)
  returnExecutable : call.memory.canExec (call.cpu.reg 1) 2 = true
  returnSeparate : ∀ i < 2, ¬OutputByte call (call.cpu.reg 1 + BitVec.ofNat 64 i)

inductive AccessKind where
  | fetch | read | write
  deriving DecidableEq

structure Access where
  kind : AccessKind
  address : Addr
  width : Nat
  deriving DecidableEq

def describe (base : Addr) (site : Site) : Observation :=
  (base + BitVec.ofNat 64 site.offset, site.instruction)

/-- Instruction granules follow Sail fetch. The load and store addresses are
the public operands of the only two data-memory instructions in this core. -/
def siteTrace (s : CPU) (site : Site) : List Access :=
  (fetchGranules (describe s.pc site).1 site.encoding).map
    (fun (address, width) => ⟨.fetch, address, width⟩) ++
  (if site.offset = 0 then [⟨.read, countAddress s, 8⟩]
    else if site.offset = 50 then [⟨.write, outputAddress s, 8⟩] else [])

def observationTrace (s : CPU) (rows : List Observation) : List Access :=
  rows.flatMap fun row =>
    match sites.find? (fun site => site.offset == (row.1 - s.pc).toNat) with
    | none => []
    | some site => siteTrace s site

def CompletedRun (start final : Invocation) (steps : Nat) (trace : List Access) : Prop :=
  ∃ observed, CompletedPath (start.cpu.reg 1) start.machine observed final.machine ∧
    final = start.withMachine final.machine ∧ steps = observed.length ∧
    trace = observationTrace start.cpu observed

def WithinGrants (start : Invocation) (access : Access) : Prop :=
  ∀ i < access.width,
    let address := access.address + BitVec.ofNat 64 i
    match access.kind with
    | .fetch => ImageByte start.cpu.pc address
    | .read => InputByte start address
    | .write => OutputByte start address

def PermittedConcurrentAccess (start : Invocation) (access : Access) : Prop :=
  ∀ i < access.width,
    let address := access.address + BitVec.ofNat 64 i
    ¬OutputByte start address ∧
      (access.kind = .write → ¬InputByte start address ∧ ¬ImageByte start.cpu.pc address)

def Conflicts (left right : Access) : Prop :=
  ∃ i < left.width, ∃ j < right.width,
    left.address + BitVec.ofNat 64 i = right.address + BitVec.ofNat 64 j ∧
      (left.kind = .write ∨ right.kind = .write)

def ReferencePostcondition (start final : Invocation) : Prop :=
  ReferenceResult start.machine start.cpu start.memory final.machine

def FramePostcondition (start final : Invocation) (trace : List Access) : Prop :=
  MemoryFootprint start.machine final.machine (outputAddress start.cpu) ∧
    ∀ access ∈ trace, WithinGrants start access

def ABIPostcondition (start final : Invocation) : Prop :=
  final.machine.regs.get? .PC = some (start.cpu.reg 1) ∧
  PreservedRegisters start.cpu final.machine

def EffectsPostcondition (start final : Invocation) : Prop :=
  SystemRegistersAgree start.machine final.machine ∧
    ∀ access ∈ (linkedSites start.memory start.cpu).flatMap (siteTrace start.cpu),
      ∀ other, PermittedConcurrentAccess start other → ¬Conflicts access other

def PublicEq (left right : Invocation) : Prop :=
  left.cpu.pc = right.cpu.pc ∧ left.cpu.reg 10 = right.cpu.reg 10 ∧
    outputAddress left.cpu = outputAddress right.cpu ∧
    countWord left.memory left.cpu = countWord right.memory right.cpu

structure ProtectedEq (left right : Invocation) : Prop where
  publicView : PublicEq left right
  link : left.cpu.reg 1 = right.cpu.reg 1
  shared : ∀ address, InputByte left address ∨ ImageByte left.cpu.pc address →
    left.machine.mem.get? address.toNat = right.machine.mem.get? address.toNat

def OutcomeEq (left right : Invocation) : Prop :=
  readGpr left.machine 10 = readGpr right.machine 10 ∧
    left.machine.regs.get? .PC = right.machine.regs.get? .PC ∧
    (readGpr left.machine 10 = some 0 →
      ∀ i < 8, left.machine.mem.get? ((outputAddress left.cpu).toNat + i) =
        right.machine.mem.get? ((outputAddress right.cpu).toNat + i))

/-- The RV64 block sizing obligation over arbitrary actual completed runs. -/
def expected : SnappyProofs.CoreContract Invocation (List Access) where
  entry := InvocationEntry
  runs := CompletedRun
  bound := fun _ => 20
  reference := ReferencePostcondition
  footprint := FramePostcondition
  abi := ABIPostcondition
  effects := EffectsPostcondition
  publicEq := PublicEq
  protectedEq := ProtectedEq
  sameOutcome := OutcomeEq

end Snappy.CompressSize.RISCV64
