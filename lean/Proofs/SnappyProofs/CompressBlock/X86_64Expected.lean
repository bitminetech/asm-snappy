import SnappyProofs.Baseline
import SnappyProofs.CompressBlock.X86_64CallLayout
import SnappyProofs.CompressBlock.X86_64ABI

namespace Snappy.CompressBlock.X86_64

open X86 SnappyProofs

structure CallState where
  code : Val
  memory : UserRAM
  cpu : Cpu
  output : Val
  cursor : Val
  length : Nat

structure OwnedEntryWithin (out : Cpu → Extent) (s : CallState) : Prop where
  machine : CallEntryWithin out s.memory s.code s.cpu
  output : s.output = outputBase s.cpu
  cursor : s.cursor = s.cpu.regs.rdx
  length : s.length = (sourceLength s.cpu).toNat

abbrev OwnedEntry := OwnedEntryWithin outputExtent
abbrev TightOwnedEntry := OwnedEntryWithin tightOutputExtent

theorem OwnedEntry.tight {s : CallState} (entry : OwnedEntry s) : TightOwnedEntry s :=
  ⟨CallEntry.tight entry.machine, entry.output, entry.cursor, entry.length⟩

def placementEq (s t : CallState) : Prop :=
  s.code = t.code ∧ s.memory = t.memory ∧ s.output = t.output ∧ s.cursor = t.cursor ∧ s.length = t.length

def runs (s t : CallState) (n : Nat) (trace : List Access) : Prop :=
  placementEq s t ∧ Invocation s.code s.cpu t.cpu n trace

def reference (s t : CallState) : Prop :=
  t.cpu.ms = none ∧ t.cpu.regs.rax = 0 ∧
    ∃ output : ByteArray,
      SnappyReference.blockElementsEncoding
        (inputView s.cpu.mem (sourceBase s.cpu) (sourceLength s.cpu).toNat) output ∧
      spanBytes t.cpu.mem s.output output.size = output.toList ∧
      t.cpu.mem.readSize .q s.cursor = s.output + BitVec.ofNat 64 output.size

def readExtent (s : CallState) : Val → Prop := CallReadByte s.cpu

def writeExtent (s : CallState) : Val → Prop := CallWriteByte s.cpu

def Access.allowed (s : CallState) : Access → Prop
  | .fetch start width => ∀ i < width, (codeExtent s.code).contains (start + BitVec.ofNat 64 i) ∧
      s.memory.executable (start + BitVec.ofNat 64 i)
  | .read start width => ∀ i < width, readExtent s (start + BitVec.ofNat 64 i) ∧
      s.memory.readable (start + BitVec.ofNat 64 i)
  | .write start width => ∀ i < width, writeExtent s (start + BitVec.ofNat 64 i) ∧
      s.memory.writable (start + BitVec.ofNat 64 i)
  | .retire _ => True

def MayObserve (s : CallState) (loc : Val) : Prop :=
  readExtent s loc ∨ (codeExtent s.code).contains loc ∨ writeExtent s loc

/-- External borrow discipline permits shared readers and excludes any
overlap with an independently writable byte. -/
def Compatible (a b : CallState) : Prop :=
  ∀ loc, (writeExtent a loc → ¬MayObserve b loc) ∧ (writeExtent b loc → ¬MayObserve a loc)

def Access.touches (access : Access) (loc : Val) : Prop :=
  match access with
  | .fetch base width | .read base width | .write base width => ContainsByte base width loc
  | .retire _ => False

def NoConflict (left right : List Access) : Prop :=
  ∀ addr width loc, ContainsByte addr width loc →
    ((.write addr width ∈ left) → ∀ access ∈ right, ¬access.touches loc) ∧
    ((.write addr width ∈ right) → ∀ access ∈ left, ¬access.touches loc)

def ConcurrentFootprint (s : CallState) (trace : List Access) : Prop :=
  ∀ {peer peerFinal count other}, OwnedEntry peer → runs peer peerFinal count other →
    Compatible s peer → NoConflict trace other

def footprint (s t : CallState) (trace : List Access) : Prop :=
  (∀ access ∈ trace, access.allowed s) ∧
  ReadHistory (InitialKnown s.cpu) trace ∧ ConcurrentFootprint s trace ∧
  ∃ n ≤ SnappyReference.blockBound s.length,
    t.cpu.mem.readSize .q s.cursor = s.output + BitVec.ofNat 64 n ∧
    ∀ loc, (¬ContainsByte s.output n loc) → ¬(tableExtent s.cpu).contains loc →
      ¬(cursorExtent s.cpu).contains loc → ¬(stackExtent s.cpu).contains loc →
      t.cpu.mem.read loc = s.cpu.mem.read loc

def abi (s t : CallState) : Prop :=
  t.cpu.rip = callerTarget s.cpu ∧ t.cpu.regs.rsp = s.cpu.regs.rsp + 8#64 ∧
  t.cpu.regs.rbx = s.cpu.regs.rbx ∧ t.cpu.regs.rbp = s.cpu.regs.rbp ∧
  t.cpu.regs.r12 = s.cpu.regs.r12 ∧ t.cpu.regs.r13 = s.cpu.regs.r13 ∧
  t.cpu.regs.r14 = s.cpu.regs.r14 ∧ t.cpu.regs.r15 = s.cpu.regs.r15

def effects (s t : CallState) : Prop := world t.cpu = world s.cpu ∧ t.memory = s.memory

def publicEq (s t : CallState) : Prop :=
  s.code = t.code ∧ s.output = t.output ∧ s.cursor = t.cursor ∧ s.length = t.length ∧
  s.cpu.regs.rdi = t.cpu.regs.rdi ∧ sourceBase s.cpu = sourceBase t.cpu ∧
  s.cpu.regs.rsi = t.cpu.regs.rsi ∧ s.cpu.regs.rsp = t.cpu.regs.rsp ∧ callerTarget s.cpu = callerTarget t.cpu ∧
  spanBytes s.cpu.mem (sourceBase s.cpu) s.length = spanBytes t.cpu.mem (sourceBase t.cpu) t.length

def sameOutcome (s t : CallState) : Prop :=
  s.cpu.regs.rax = t.cpu.regs.rax ∧
  ∃ n ≤ SnappyReference.blockBound s.length,
    s.cpu.mem.readSize .q s.cursor = s.output + BitVec.ofNat 64 n ∧
    t.cpu.mem.readSize .q t.cursor = t.output + BitVec.ofNat 64 n ∧
    spanBytes s.cpu.mem s.output n = spanBytes t.cpu.mem t.output n

def contract : CoreContract CallState (List Access) where
  entry := OwnedEntry
  runs := runs
  bound := fun s => 22 + bodyRetirementBound s.length
  reference := reference
  footprint := footprint
  abi := abi
  effects := effects
  publicEq := publicEq
  protectedEq := publicEq
  sameOutcome := sameOutcome

def expected : Prop := Equal contract

end Snappy.CompressBlock.X86_64
