import SnappyProofs.Baseline
import SnappyModels.ReadLengthARM64Trace
import SnappyReference.Block

namespace Snappy.ReadLength.ARM64

open Arm64 SnappyProofs

/-- An extent supplied independently of the length in the Snappy span. -/
structure Region where
  base : Addr
  size : Nat
  deriving DecidableEq

def Region.valid (r : Region) : Prop := r.base.toNat + r.size ≤ 2 ^ 64

def Region.contains (r : Region) (a : Access) : Prop :=
  r.base.toNat ≤ a.base.toNat ∧ a.base.toNat + a.bytes ≤ r.base.toNat + r.size

def Region.disjoint (a b : Region) : Prop :=
  a.size = 0 ∨ b.size = 0 ∨
    a.base.toNat + a.size ≤ b.base.toNat ∨ b.base.toNat + b.size ≤ a.base.toNat

/-- Caller's read and write grants, return link, and public input bytes. -/
structure Placement where
  codeBase : Addr
  span : Region
  input : Region
  output : Region
  bytes : List UInt8
  deriving DecidableEq

def Placement.code (p : Placement) : Region := ⟨p.codeBase, 96⟩

structure CallState where
  call : Placement
  cpu : State

def Outside (base pc : Addr) : Prop :=
  ∀ i : Fin Image.arm64Words.length, pc ≠ base + BitVec.ofNat 64 (4 * i.val)

/-- The loader and caller provide valid grants and readable descriptor/byte
contents. The mutable record is disjoint from immutable input and code. -/
def callEntry (start : CallState) : Prop :=
  let p := start.call
  let s := start.cpu
  p.code.valid ∧ p.span.valid ∧ p.input.valid ∧ p.output.valid ∧
  16 ≤ p.span.size ∧ p.bytes.length ≤ p.input.size ∧ 16 ≤ p.output.size ∧
  p.output.disjoint p.code ∧ p.output.disjoint p.span ∧ p.output.disjoint p.input ∧
  p.span.base.toNat % 8 = 0 ∧ p.output.base.toNat % 8 = 0 ∧ s.sp.toNat % 16 = 0 ∧
  s.pc = p.codeBase ∧ s.status = .Running ∧ Outside p.codeBase (s.readReg64 .lr) ∧
  HasImage p.codeBase s.mem ∧
  s.readReg64 .x0 = p.span.base ∧ s.readReg64 .x1 = p.output.base ∧
  s.mem.read64 p.span.base = p.input.base ∧
  (s.mem.read64 (p.span.base + 8#64)).toNat = p.bytes.length ∧
  s.mem.canRead p.span.base 8 = true ∧ s.mem.canRead (p.span.base + 8#64) 8 = true ∧
  s.mem.canWrite p.output.base 8 = true ∧ s.mem.canWrite (p.output.base + 8#64) 8 = true ∧
  ∀ j b, p.bytes[j]? = some b →
    let a := p.input.base + BitVec.ofNat 64 j
    s.mem.canRead a 1 = true ∧ s.mem.read8 a = b.toBitVec

/-- The only completed runs are fetched, stop at the caller's link, and keep
the invocation placement. The link is outside the image as required by entry. -/
def callRuns (start finish : CallState) (steps : Nat) (trace : List Event) : Prop :=
  finish.call = start.call ∧ trace.length = steps ∧ finish.cpu.status = .Running ∧
    finish.cpu.pc = start.cpu.readReg64 .lr ∧ Path start.call.codeBase trace start.cpu finish.cpu

def expectedTrace (start : CallState) : List Event :=
  let p := start.call
  prologue p.codeBase start.cpu.sp p.span.base ++
    loopSchedule p.codeBase start.cpu.sp p.input.base 5 0 p.bytes ++
    epilogue p.codeBase start.cpu.sp p.output.base (SnappyReference.readLength p.bytes).isSome

def callReference (start finish : CallState) : Prop :=
  let p := start.call
  match SnappyReference.readLength p.bytes with
  | none => finish.cpu.readReg64 .x0 = 2 ∧ finish.cpu.mem = start.cpu.mem
  | some (n, used) =>
    finish.cpu.readReg64 .x0 = 0 ∧
    finish.cpu.mem = (start.cpu.mem.write64 p.output.base (BitVec.ofNat 64 n)).write64
      (p.output.base + 8#64) (BitVec.ofNat 64 used)

def accessesWithin (p : Placement) (trace : List Event) : Prop :=
  ∀ e ∈ trace, p.code.contains ⟨e.pc, 4⟩ ∧
    (∀ r ∈ e.reads, p.span.contains r ∨ p.input.contains r) ∧
    (∀ w ∈ e.writes, p.output.contains w)

def callFootprint (start finish : CallState) (trace : List Event) : Prop :=
  accessesWithin start.call trace ∧
    ∀ a, ¬start.call.output.contains ⟨a, 1⟩ →
      finish.cpu.mem.cells a = start.cpu.mem.cells a

def callABI (start finish : CallState) : Prop :=
  callerFrame finish.cpu = callerFrame start.cpu ∧ finish.cpu.pc = start.cpu.readReg64 .lr

/-- No modeled OS interaction or ownership/environment update. Flags and
procedure scratch registers are handled in the ABI projection. -/
def callEffects (start finish : CallState) : Prop :=
  finish.cpu.trace = start.cpu.trace ∧
    finish.cpu.oracleIdx = start.cpu.oracleIdx ∧ finish.cpu.fs = start.cpu.fs

def publicEq (a b : CallState) : Prop :=
  a.call.codeBase = b.call.codeBase ∧
  a.call.span = b.call.span ∧ a.call.input = b.call.input ∧ a.call.output = b.call.output ∧
  a.call.bytes.length = b.call.bytes.length ∧ a.call.bytes.take 5 = b.call.bytes.take 5 ∧
  a.cpu.sp = b.cpu.sp ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

def sameOutcome (a b : CallState) : Prop :=
  a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0 ∧
  (a.cpu.readReg64 .x0 = 0 →
    a.cpu.mem.read64 a.call.output.base = b.cpu.mem.read64 b.call.output.base ∧
    a.cpu.mem.read64 (a.call.output.base + 8#64) =
      b.cpu.mem.read64 (b.call.output.base + 8#64))

def contract : CoreContract CallState (List Event) where
  entry := callEntry
  runs := callRuns
  bound := fun _ => 82
  reference := callReference
  footprint := callFootprint
  abi := callABI
  effects := callEffects
  publicEq := publicEq
  protectedEq := publicEq
  sameOutcome := sameOutcome

/-- The independently registerable baseline statement for this target. -/
def expected : Prop := SnappyProofs.Equal contract

end Snappy.ReadLength.ARM64
