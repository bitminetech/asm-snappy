import SnappyProofs.CompressBlock.ARM64LayoutSpec
import SnappyProofs.CompressBlock.ARM64Trace

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- Ordinary readable descriptors and source, separated writable output
and scratch, and the caller continuation. -/
structure CallEntry (base : Addr) (s : State) : Prop where
  image : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  descriptor : s.mem.canRead (s.readReg64 .x0) 8 = true
  length : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true
  cursorRead : s.mem.canRead (s.readReg64 .x2) 8 = true
  cursorWrite : s.mem.canWrite (s.readReg64 .x2) 8 = true
  cursorCode : ∀ i < 8, OutsideCode base (s.readReg64 .x2 + BitVec.ofNat 64 i)
  cursorOutput : ∀ i < 8, ∀ j < SnappyReference.blockBound (callCount s),
    callOutput s + BitVec.ofNat 64 j ≠ s.readReg64 .x2 + BitVec.ofNat 64 i
  count : callCount s ≤ 65536
  scratchNoWrap : (s.readReg64 .x1).toNat + 32768 < 2 ^ 64
  work : WorkExtents base s.mem (callSource s) (s.readReg64 .x1) (callCount s)
  output : OutputExtent base s.mem (callOutput s) (SnappyReference.blockBound (callCount s))
  sourceOutput : ∀ i < callCount s, ∀ j < SnappyReference.blockBound (callCount s),
    callSource s + BitVec.ofNat 64 i ≠ callOutput s + BitVec.ofNat 64 j
  tableOutput : ∀ i < 32768, ∀ j < SnappyReference.blockBound (callCount s),
    s.readReg64 .x1 + BitVec.ofNat 64 i ≠ callOutput s + BitVec.ofNat 64 j
  returnOutside : ReturnOutside base s

/-- A byte belongs to this extent at one of its explicit offsets. -/
def InExtent (base : Addr) (size : Nat) (a : Addr) : Prop :=
  ∃ i < size, a = base + BitVec.ofNat 64 i

def readableCall (s : State) (a : Addr) : Prop :=
  InExtent (s.readReg64 .x0) 8 a ∨
  InExtent (s.readReg64 .x0 + 8#64) 8 a ∨
  InExtent (s.readReg64 .x2) 8 a ∨
  InExtent (callSource s) (callCount s) a ∨
  InExtent (s.readReg64 .x1) 32768 a

def writableCall (s : State) (a : Addr) : Prop :=
  InExtent (s.readReg64 .x2) 8 a ∨
  InExtent (s.readReg64 .x1) 32768 a ∨
  InExtent (callOutput s) (SnappyReference.blockBound (callCount s)) a

/-- Every byte touched by an observed access belongs to the admitted extent for it. -/
def Access.within (reads writes executes : Addr → Prop) : Access → Prop
  | .fetch a => ∀ i < 4, executes (a + BitVec.ofNat 64 i)
  | .read a n => ∀ i < n, reads (a + BitVec.ofNat 64 i)
  | .write a n => ∀ i < n, writes (a + BitVec.ofNat 64 i)
  | .retire _ => True

def publicRead (s : State) (a : Addr) : Prop :=
  InExtent (s.readReg64 .x0) 8 a ∨
  InExtent (s.readReg64 .x0 + 8#64) 8 a ∨
  InExtent (s.readReg64 .x2) 8 a ∨
  InExtent (callSource s) (callCount s) a

def scratchByte (s : State) (a : Addr) : Prop := InExtent (s.readReg64 .x1) 32768 a

/-- The writable scratch and output are exclusive of the readable arguments. -/
structure ScratchIsolation (base : Addr) (s : State) : Prop where
  read : ∀ a, publicRead s a → ¬scratchByte s a
  output : ∀ a, publicRead s a → ¬InExtent (callOutput s) (SnappyReference.blockBound (callCount s)) a

/-- The caller's visible descriptor geometry and admitted shared input bytes. -/
structure PublicMemoryAgree (s t : State) : Prop where
  descriptor : s.readReg64 .x0 = t.readReg64 .x0
  scratch : s.readReg64 .x1 = t.readReg64 .x1
  cursor : s.readReg64 .x2 = t.readReg64 .x2
  source : callSource s = callSource t
  size : callCount s = callCount t
  dest : callOutput s = callOutput t
  input : ∀ a, publicRead s a → s.mem.read8 a = t.mem.read8 a

structure PublicCallAgree (s t : State) : Prop where
  memory : PublicMemoryAgree s t
  link : s.readReg64 .lr = t.readReg64 .lr



end Snappy.CompressBlock.ARM64
