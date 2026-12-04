import SnappyProofs.Baseline
import SnappyProofs.ReadLength.RISCV64FetchedInvocation

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar

def callEntry (s : CallState) : Prop :=
  Entry s ∧ AccessGrants s ∧ WritableFetchGrants s ∧
    s.memory.canExec (s.view.reg 1#5) 2 = true ∧
    ∀ i < 2, ¬s.call.output.contains (s.view.reg 1#5 + BitVec.ofNat 64 i) 1

def withMachine (start : CallState) (machine : RegisterMachine) : CallState :=
  ⟨start.call, machine, start.view, start.memory⟩

def callRuns (start final : CallState) (steps : Nat) (trace : List Event) : Prop :=
  final = withMachine start final.machine ∧ trace.length = steps ∧
    final.machine.regs.get? .PC = some (start.view.reg 1#5) ∧
    FetchedPath start.call.codeBase trace start.machine final.machine

def callReference (start final : CallState) : Prop :=
  match SnappyReference.readLength start.call.bytes with
  | none => readGpr final.machine 10#5 = some 2#64 ∧ final.machine.mem = start.machine.mem
  | some (n, used) => readGpr final.machine 10#5 = some 0#64 ∧
    RAMAgrees (referenceMemory start n used) final.machine

def callFootprint (start final : CallState) (trace : List Event) : Prop :=
  accessesWithin start.call trace ∧ MemoryOutside start final.machine

def callABI (start final : CallState) : Prop :=
  final.machine.regs.get? .PC = some (start.view.reg 1#5) ∧
    ∀ r, PreservedRegister r → readGpr final.machine r = some (start.view.reg r)

/-- Shared input and executable bytes may be read by other invocations.
Their writes are confined to regions disjoint from these grants and every
concurrent access is disjoint from the exclusively owned output. -/
def PermittedConcurrentAccess (s : CallState) (access : Access) : Prop :=
  ∀ i < access.size,
    let a := access.address + BitVec.ofNat 64 i
    ¬s.call.output.contains a 1 ∧
      (access.kind = .write → ¬s.call.descriptor.contains a 1 ∧ ¬s.call.input.contains a 1 ∧
        ¬s.call.executable.contains a 1)

def conflicts (a b : Access) : Prop :=
  ∃ i < a.size, ∃ j < b.size, a.address + BitVec.ofNat 64 i = b.address + BitVec.ofNat 64 j ∧
    (a.kind = .write ∨ b.kind = .write)

def callEffects (start final : CallState) : Prop :=
  SystemRegistersAgree start.machine final.machine ∧
    ∀ access ∈ (invocationTrace start).flatten,
      ∀ other, PermittedConcurrentAccess start other → ¬conflicts access other

def publicEq (a b : CallState) : Prop :=
  a.call.codeBase = b.call.codeBase ∧ a.call.descriptor = b.call.descriptor ∧
  a.call.input = b.call.input ∧ a.call.output = b.call.output ∧
  a.call.bytes.length = b.call.bytes.length ∧ a.call.bytes.take 5 = b.call.bytes.take 5 ∧
  a.view.reg 1#5 = b.view.reg 1#5

def sameOutcome (a b : CallState) : Prop :=
  readGpr a.machine 10#5 = readGpr b.machine 10#5 ∧
  a.machine.regs.get? .PC = b.machine.regs.get? .PC ∧
  (readGpr a.machine 10#5 = some 0#64 →
    ∀ i < 16, a.machine.mem.get? ((a.call.output.base + BitVec.ofNat 64 i).toNat) =
      b.machine.mem.get? ((b.call.output.base + BitVec.ofNat 64 i).toNat))

def contract : SnappyProofs.CoreContract CallState (List Event) where
  entry := callEntry
  runs := callRuns
  bound := fun _ => 84
  reference := callReference
  footprint := callFootprint
  abi := callABI
  effects := callEffects
  publicEq := publicEq
  protectedEq := publicEq
  sameOutcome := sameOutcome

end Snappy.ReadLength.RISCV64
