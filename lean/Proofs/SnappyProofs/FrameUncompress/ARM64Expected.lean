import SnappyProofs.Baseline
import SnappyProofs.FrameUncompress.ARM64RunModel
import SnappyReference.Frame

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region)
open Snappy.UncompressBlock.ARM64 (Access AccessKind ByteView)

def ReferenceAt (s : Invocation) (cpu : State) : Prop :=
  cpu.mem.read64 s.output = s.cpu.mem.read64 s.output ∧
  match SnappyReference.frameUncompress s.bytes s.length s.capacity with
  | .ok (bytes, consumed) =>
    cpu.readReg64 .x0 = 0#64 ∧ bytes.size = s.length ∧
      cpu.mem.read64 s.consumed = BitVec.ofNat 64 consumed ∧
      cpu.mem.read64 (s.output + 8#64) = 24#64 ∧
      cpu.mem.read64 (s.output + 16#64) = BitVec.ofNat 64 s.length ∧
      ByteView cpu.mem (s.output + 24#64) bytes
  | .error reason => cpu.readReg64 .x0 = BitVec.ofNat 64 reason.status

def ByteIn (regions : List Region) (a : Addr) : Prop :=
  ∃ region ∈ regions, region.contains ⟨a, 1⟩

def MutableByte (s : Invocation) (a : Addr) : Prop := ByteIn (mutableRegions s) a

def FetchByte (s : Invocation) (a : Addr) : Prop := ByteIn (codeRegions s) a

def BorrowedByte (s : Invocation) (a : Addr) : Prop := ByteIn (borrowedRegions s) a

def StackByte (s : Invocation) (a : Addr) : Prop := (frameRegion s).contains ⟨a, 1⟩

def CapacityByte (s : Invocation) (a : Addr) : Prop :=
  (⟨s.output, 8⟩ : Region).contains ⟨a, 1⟩

def Touched (event : Access) (a : Addr) : Prop :=
  ∃ offset < event.bytes, a = event.base + BitVec.ofNat 64 offset

def OwnsEvent (s : Invocation) (earlier : List Access) (event : Access) : Prop :=
  ∀ a, Touched event a →
    match event.kind with
    | .fetch => FetchByte s a
    | .write => MutableByte s a
    | .read => BorrowedByte s a ∨ StackByte s a ∨ CapacityByte s a ∨
      (outputRegion s).contains ⟨a, 1⟩ ∧ ∃ w ∈ earlier, w.kind = .write ∧ Touched w a

def PermittedForeign (s : Invocation) (event : Access) : Prop :=
  ∀ a, Touched event a → ¬MutableByte s a ∧
    (event.kind = .write → ¬(BorrowedByte s a ∨ FetchByte s a))

def Conflicts (left right : Access) : Prop :=
  ∃ a, Touched left a ∧ Touched right a ∧ (left.kind = .write ∨ right.kind = .write)

def Footprint (s finish : Invocation) (trace : List Access) : Prop :=
  (∀ earlier event later, trace = earlier ++ event :: later → OwnsEvent s earlier event ∧
    ∀ concurrent, PermittedForeign s concurrent → ¬Conflicts event concurrent) ∧
  ∀ a, ¬MutableByte s a → finish.cpu.mem.cells a = s.cpu.mem.cells a

structure ABI (s finish : Invocation) : Prop where
  stack : finish.cpu.sp = s.cpu.sp
  link : finish.cpu.readReg64 .lr = s.cpu.readReg64 .lr
  saved : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → finish.cpu.regs.regs i = s.cpu.regs.regs i
  vector : finish.cpu.vregs = s.cpu.vregs

structure Effects (s finish : Invocation) : Prop where
  permissions : ∀ a, finish.cpu.mem.perm a = s.cpu.mem.perm a
  trace : finish.cpu.trace = s.cpu.trace
  filesystem : finish.cpu.fs = s.cpu.fs
  oracle : finish.cpu.oracleIdx = s.cpu.oracleIdx

/-- Framed bytes are public to this decoder, including the bytes used as
CRC table selectors. Old destination and old stack contents are unrestricted. -/
structure PublicEq (left right : Invocation) : Prop where
  code : left.code = right.code
  stack : left.stack = right.stack
  input : left.input = right.input
  data : left.data = right.data
  wanted : left.wanted = right.wanted
  output : left.output = right.output
  consumed : left.consumed = right.consumed
  stream : left.bytes = right.bytes
  length : left.length = right.length
  capacity : left.capacity = right.capacity
  link : left.cpu.readReg64 .lr = right.cpu.readReg64 .lr

def OutcomeEq (left right : Invocation) : Prop :=
  left.cpu.readReg64 .x0 = right.cpu.readReg64 .x0 ∧ left.cpu.pc = right.cpu.pc ∧
  (left.cpu.readReg64 .x0 = 0#64 →
    left.cpu.mem.read64 left.consumed = right.cpu.mem.read64 right.consumed ∧
    left.cpu.mem.read64 (left.output + 8#64) = right.cpu.mem.read64 (right.output + 8#64) ∧
    left.cpu.mem.read64 (left.output + 16#64) = right.cpu.mem.read64 (right.output + 16#64) ∧
    ∀ i < left.length,
      left.cpu.mem.read8 (left.output + 24#64 + BitVec.ofNat 64 i) =
        right.cpu.mem.read8 (right.output + 24#64 + BitVec.ofNat 64 i))

def expected : SnappyProofs.CoreContract Invocation (List Access) where
  entry := Entry
  runs := Runs
  bound s := 64 + (6 * s.length + 700) * s.bytes.size + 14 * s.length
  reference s finish := ReferenceAt s finish.cpu
  footprint := Footprint
  abi := ABI
  effects := Effects
  publicEq := PublicEq
  protectedEq := PublicEq
  sameOutcome := OutcomeEq

end Snappy.FrameUncompress.ARM64
