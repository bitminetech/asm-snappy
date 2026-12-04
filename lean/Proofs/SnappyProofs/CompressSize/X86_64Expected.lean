import SnappyProofs.Baseline
import SnappyProofs.CompressSize.EthLib
import SnappyProofs.CompressSize.X86_64Execution

namespace Snappy.CompressSize.X86_64

open X86

/-- Caller-established access grants for the core call. They are borrowed
during synchronous execution, and the result retains the same grants. -/
structure Grants where
  read : Val → Prop
  write : Val → Prop
  execute : Val → Prop
  canonicalRead : ∀ address, read address → canonical address = true
  canonicalWrite : ∀ address, write address → canonical address = true
  canonicalExecute : ∀ address, execute address → canonical address = true

/-- The accessible input extent and output address come from the caller,
independently of the untrusted bytes in memory. -/
structure Invocation where
  cpu : Cpu
  grants : Grants
  inputExtent : Nat
  output : Val

def rangePermitted (grant : Val → Prop) (base : Val) (length : Nat) : Prop :=
  ∀ i < length, grant (base + BitVec.ofNat 64 i)

def inputSize (call : Invocation) : Nat :=
  (call.cpu.mem.readSize .q call.cpu.regs.rdi).toNat

def inputOffset (call : Invocation) : Nat :=
  (call.cpu.mem.readSize .q (call.cpu.regs.rdi + 8#64)).toNat

structure InvocationEntry (call : Invocation) : Prop where
  live : call.cpu.ms = none
  outputAddress : call.cpu.regs.rsi = call.output
  image : ImageLoaded call.cpu.rip call.cpu.mem
  branchCanonical : canonical (call.cpu.rip + 72#64) = true
  returnCanonical : canonical (call.cpu.mem.readSize .q call.cpu.regs.rsp) = true
  inputAlignment : call.cpu.regs.rdi.toNat % 8 = 0
  outputAlignment : call.output.toNat % 8 = 0
  stackAlignment : call.cpu.regs.rsp.toNat % 16 = 8
  directionClear : call.cpu.flags.df = false
  headerExtent : 24 ≤ inputSize call
  accessible : inputSize call ≤ call.inputExtent
  offsetAfterHeader : 24 ≤ inputOffset call
  offsetAlignment : inputOffset call % 8 = 0
  payloadFits : inputOffset call + (countWord call.cpu).toNat ≤ inputSize call
  inputNoWrap : call.cpu.regs.rdi.toNat + call.inputExtent ≤ 2 ^ 64
  outputNoWrap : call.output.toNat + 8 ≤ 2 ^ 64
  stackNoWrap : call.cpu.regs.rsp.toNat + 8 ≤ 2 ^ 64
  codeNoWrap : call.cpu.rip.toNat + 78 ≤ 2 ^ 64
  inputSeparated : ∀ i < call.inputExtent, ∀ j < 8,
    call.cpu.regs.rdi + BitVec.ofNat 64 i ≠ call.output + BitVec.ofNat 64 j
  stackSeparated : WordsDisjoint call.cpu.regs.rsp call.output
  codeSeparated : CodeDisjoint call.cpu.rip call.output
  readInput : rangePermitted call.grants.read call.cpu.regs.rdi call.inputExtent
  readStack : rangePermitted call.grants.read call.cpu.regs.rsp 8
  writeOutput : rangePermitted call.grants.write call.output 8
  executeImage : ∀ site ∈ sites, rangePermitted call.grants.execute
    (call.cpu.rip + BitVec.ofNat 64 site.offset) site.bytes.length

def permitted (grants : Grants) (access : Access) : Prop :=
  let grant := match access.kind with
    | .fetch => grants.execute
    | .read => grants.read
    | .write => grants.write
  rangePermitted grant access.address access.width

def invocationRuns (start final : Invocation) (steps : Nat) (trace : List (List Access)) : Prop :=
  steps = trace.length ∧ final = { start with cpu := final.cpu } ∧
    runFetched start.cpu.rip 22 start.cpu = some (final.cpu, trace)

def invocationReference (start final : Invocation) : Prop :=
  let before := start.cpu
  let after := final.cpu
  match SnappyReference.compressSize (countWord before).toNat with
  | .error refusal =>
      after.regs.rax = BitVec.ofNat 64 refusal.status ∧ after.mem = before.mem
  | .ok size =>
      after.regs.rax = 0#64 ∧
      after.mem = before.mem.writeSize .q start.output (BitVec.ofNat 64 size)

def invocationFootprint (start final : Invocation) (trace : List (List Access)) : Prop :=
  (∀ instruction ∈ trace, ∀ access ∈ instruction, permitted start.grants access) ∧
    (∀ address, (∀ j < 8, address ≠ start.output + BitVec.ofNat 64 j) →
      final.cpu.mem.read address = start.cpu.mem.read address)

def invocationABI (start final : Invocation) : Prop :=
  let before := start.cpu
  let after := final.cpu
  after.ms = none ∧ after.rip = before.mem.readSize .q before.regs.rsp ∧
    after.regs.rsp = before.regs.rsp + 8#64 ∧
    after.regs.rbx = before.regs.rbx ∧ after.regs.rbp = before.regs.rbp ∧
    after.regs.r12 = before.regs.r12 ∧ after.regs.r13 = before.regs.r13 ∧
    after.regs.r14 = before.regs.r14 ∧ after.regs.r15 = before.regs.r15 ∧
    after.xmm = before.xmm ∧ after.flags.df = false ∧ after.mxcsr = before.mxcsr

/-- Other live accesses avoid the exclusive write grants. Their stores
also avoid this call's read and instruction-fetch grants. -/
def permittedConcurrent (grants : Grants) (other : Access) : Prop :=
  ∀ i < other.width,
    let address := other.address + BitVec.ofNat 64 i
    ¬grants.write address ∧
      (other.kind = .write → ¬grants.read address ∧ ¬grants.execute address)

def conflicts (left right : Access) : Prop :=
  ∃ i < left.width, ∃ j < right.width,
    left.address + BitVec.ofNat 64 i = right.address + BitVec.ofNat 64 j ∧
      (left.kind = .write ∨ right.kind = .write)

def invocationEffects (start final : Invocation) : Prop :=
  final.grants = start.grants ∧ final.inputExtent = start.inputExtent ∧ final.output = start.output ∧
    (∀ instruction ∈ callTrace start.cpu, ∀ access ∈ instruction, ∀ other,
      permittedConcurrent start.grants other → ¬conflicts access other)

/-- The count, entry address, and buffer and stack addresses are public. -/
def samePublic (left right : Invocation) : Prop :=
  left.cpu.rip = right.cpu.rip ∧ left.cpu.regs.rdi = right.cpu.regs.rdi ∧
    left.cpu.regs.rsi = right.cpu.regs.rsi ∧ left.cpu.regs.rsp = right.cpu.regs.rsp ∧
    countWord left.cpu = countWord right.cpu

def sameProtected (left right : Invocation) : Prop :=
  samePublic left right ∧
    left.cpu.mem.readSize .q left.cpu.regs.rsp = right.cpu.mem.readSize .q right.cpu.regs.rsp

def observableResult (left right : Invocation) : Prop :=
  left.cpu.regs.rax = right.cpu.regs.rax ∧ left.cpu.rip = right.cpu.rip ∧
    (left.cpu.regs.rax = 0#64 → ∀ i < 8,
      left.cpu.mem.read (left.output + BitVec.ofNat 64 i) =
        right.cpu.mem.read (right.output + BitVec.ofNat 64 i))

def contract : SnappyProofs.CoreContract Invocation (List (List Access)) where
  entry := InvocationEntry
  runs := invocationRuns
  bound := fun _ => 22
  reference := invocationReference
  footprint := invocationFootprint
  abi := invocationABI
  effects := invocationEffects
  publicEq := samePublic
  protectedEq := sameProtected
  sameOutcome := observableResult

end Snappy.CompressSize.X86_64
