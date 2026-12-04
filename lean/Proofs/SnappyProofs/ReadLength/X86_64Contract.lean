import SnappyModels.ReadLengthX86Trace
import SnappyProofs.Baseline
import SnappyReference.Block

namespace Snappy.ReadLength.X86_64
open X86 SnappyProofs

/-- Mapped byte extents and nonwrapping linear addresses. The CPU's memory
semantics is flat, so execute, read and exclusive write grants are supplied
by the loader and caller. -/
structure Region where
  base : Val
  size : Nat
  deriving DecidableEq

def Region.valid (r : Region) : Prop :=
  r.base.toNat + r.size ≤ 2 ^ 64 ∧
  ∀ i < r.size, canonical (r.base + BitVec.ofNat 64 i) = true

def Region.contains (r : Region) (a : Val) (n : Nat) : Prop :=
  r.base.toNat ≤ a.toNat ∧ a.toNat + n ≤ r.base.toNat + r.size

def Region.disjoint (a b : Region) : Prop :=
  a.size = 0 ∨ b.size = 0 ∨
    a.base.toNat + a.size ≤ b.base.toNat ∨ b.base.toNat + b.size ≤ a.base.toNat

structure Placement where
  codeBase : Val
  descriptor : Region
  input : Region
  output : Region
  stack : Region
  bytes : List UInt8
  deriving DecidableEq

def Placement.code (p : Placement) : Region := ⟨p.codeBase, 79⟩

/-- The execute and read authorities permit byte reads within the stated
mapped extents. The caller exclusively owns the output. -/
structure Grants where
  execute : Region → Prop
  read : Region → Prop
  exclusiveWrite : Region → Prop

structure CallState where
  call : Placement
  grants : Grants
  cpu : Cpu

structure callEntry (start : CallState) : Prop where
  codeValid : start.call.code.valid
  descriptorValid : start.call.descriptor.valid
  inputValid : start.call.input.valid
  outputValid : start.call.output.valid
  stackValid : start.call.stack.valid
  descriptorSize : 16 ≤ start.call.descriptor.size
  inputSize : start.call.bytes.length ≤ start.call.input.size
  outputSize : 16 ≤ start.call.output.size
  stackSize : 8 ≤ start.call.stack.size
  stackTopValid : start.call.stack.base.toNat + 8 < 2 ^ 64
  descriptorAlign : start.call.descriptor.base.toNat % 8 = 0
  outputAlign : start.call.output.base.toNat % 8 = 0
  stackAlign : start.call.stack.base.toNat % 16 = 8
  codeGrant : start.grants.execute start.call.code
  descriptorGrant : start.grants.read start.call.descriptor
  inputGrant : start.grants.read start.call.input
  stackGrant : start.grants.read start.call.stack
  outputGrant : start.grants.exclusiveWrite start.call.output
  separateCode : start.call.output.disjoint start.call.code
  separateDescriptor : start.call.output.disjoint start.call.descriptor
  separateInput : start.call.output.disjoint start.call.input
  separateStack : start.call.output.disjoint start.call.stack
  pc : start.cpu.rip = start.call.codeBase
  running : start.cpu.ms = none
  direction : start.cpu.flags.df = false
  returnCanonical : canonical (start.cpu.mem.readSize .q start.call.stack.base) = true
  returnOutside : ¬start.call.code.contains (start.cpu.mem.readSize .q start.call.stack.base) 1
  image : ImageLoaded start.call.codeBase start.cpu.mem
  descriptorAddress : start.cpu.regs.rdi = start.call.descriptor.base
  outputAddress : start.cpu.regs.rsi = start.call.output.base
  stackAddress : start.cpu.regs.rsp = start.call.stack.base
  inputAddress : start.cpu.mem.readSize .q start.call.descriptor.base = start.call.input.base
  count : (start.cpu.mem.readSize .q (start.call.descriptor.base + 8#64)).toNat =
    start.call.bytes.length
  bytes : ∀ j b, start.call.bytes[j]? = some b →
    start.cpu.mem.read (start.call.input.base + BitVec.ofNat 64 j) = b.toBitVec

def callRuns (start finish : CallState) (steps : Nat) (trace : List (List Access)) : Prop :=
  finish.call = start.call ∧ finish.grants = start.grants ∧ trace.length = steps ∧
    finish.cpu.ms = none ∧ finish.cpu.rip = start.cpu.mem.readSize .q start.call.stack.base ∧
    Path start.call.codeBase trace start.cpu finish.cpu

def callReference (start finish : CallState) : Prop :=
  match SnappyReference.readLength start.call.bytes with
  | none => finish.cpu.regs.rax = 2 ∧ finish.cpu.mem = start.cpu.mem
  | some (n, used) => finish.cpu.regs.rax = 0 ∧
    finish.cpu.mem = (start.cpu.mem.writeSize .q start.call.output.base (BitVec.ofNat 64 n)).writeSize .q
      (start.call.output.base + 8#64) (BitVec.ofNat 64 used)

def permitted (p : Placement) (access : Access) : Prop :=
  match access.kind with
  | .fetch => p.code.contains access.address access.width
  | .read => p.descriptor.contains access.address access.width ∨
    p.input.contains access.address access.width ∨ p.stack.contains access.address access.width
  | .write => p.output.contains access.address access.width

def accessesWithin (p : Placement) (trace : List (List Access)) : Prop :=
  ∀ e ∈ trace, ∀ a ∈ e, permitted p a

def callFootprint (start finish : CallState) (trace : List (List Access)) : Prop :=
  accessesWithin start.call trace ∧
    ∀ a, ¬start.call.output.contains a 1 → finish.cpu.mem.read a = start.cpu.mem.read a

def callABI (start finish : CallState) : Prop :=
  frameView finish.cpu = frameView start.cpu ∧
  finish.cpu.regs.rsp = start.cpu.regs.rsp + 8#64 ∧
  finish.cpu.rip = start.cpu.mem.readSize .q start.call.stack.base

/-- The trace has only machine fetch and memory events. The invocation
preserves modeled segment and floating-point state and caller grants. -/
def callEffects (start finish : CallState) : Prop :=
  finish.cpu.ms = none ∧ finish.grants = start.grants ∧
  finish.cpu.fsBase = start.cpu.fsBase ∧ finish.cpu.gsBase = start.cpu.gsBase ∧
  finish.cpu.mxcsr = start.cpu.mxcsr

def publicEq (a b : CallState) : Prop :=
  a.call.codeBase = b.call.codeBase ∧ a.call.descriptor = b.call.descriptor ∧
  a.call.input = b.call.input ∧ a.call.output = b.call.output ∧ a.call.stack = b.call.stack ∧
  a.call.bytes.length = b.call.bytes.length ∧ a.call.bytes.take 5 = b.call.bytes.take 5 ∧
  a.cpu.mem.readSize .q a.call.stack.base = b.cpu.mem.readSize .q b.call.stack.base

def sameOutcome (a b : CallState) : Prop :=
  a.cpu.regs.rax = b.cpu.regs.rax ∧
  (a.cpu.regs.rax = 0 →
    a.cpu.mem.readSize .q a.call.output.base = b.cpu.mem.readSize .q b.call.output.base ∧
    a.cpu.mem.readSize .q (a.call.output.base + 8#64) =
      b.cpu.mem.readSize .q (b.call.output.base + 8#64))

def contract : CoreContract CallState (List (List Access)) where
  entry := callEntry
  runs := callRuns
  bound := fun _ => 89
  reference := callReference
  footprint := callFootprint
  abi := callABI
  effects := callEffects
  publicEq := publicEq
  protectedEq := publicEq
  sameOutcome := sameOutcome

end Snappy.ReadLength.X86_64
