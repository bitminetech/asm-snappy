import SnappyProofs.CompressBlock.ARM64Permissions
import SnappyReference.Block

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- The byte contents of an admitted span in the ARM memory model. -/
def spanBytes (m : Memory) (a : Addr) (n : Nat) : List UInt8 :=
  List.ofFn fun i : Fin n => UInt8.ofBitVec (m.read8 (a + BitVec.ofNat 64 i.val))

def callSource (s : State) : Addr := s.mem.read64 (s.readReg64 .x0)
def callCount (s : State) : Nat := (s.mem.read64 (s.readReg64 .x0 + 8#64)).toNat
def callOutput (s : State) : Addr := s.mem.read64 (s.readReg64 .x2)
def callInput (s : State) : ByteArray := (spanBytes s.mem (callSource s) (callCount s)).toByteArray

def Away (base : Addr) (size : Nat) (loc : Addr) : Prop :=
  ∀ i < size, loc ≠ base + BitVec.ofNat 64 i

/-- Source and maximum scratch extents of one compressor invocation. -/
structure WorkExtents (base : Addr) (m : Memory) (src table : Addr) (length : Nat) : Prop where
  source : ∀ offset bytes, offset + bytes ≤ length →
    m.canRead (src + BitVec.ofNat 64 offset) bytes = true
  scratchRead : ∀ offset bytes, offset + bytes ≤ 32768 →
    m.allPerm (·.r) (table + BitVec.ofNat 64 offset) bytes = true
  scratchWrite : ∀ offset bytes, offset + bytes ≤ 32768 →
    m.canWrite (table + BitVec.ofNat 64 offset) bytes = true
  scratchCode : ∀ offset < 32768, OutsideCode base (table + BitVec.ofNat 64 offset)
  separate : ∀ i < length, ∀ j < 32768, src + BitVec.ofNat 64 i ≠ table + BitVec.ofNat 64 j

def outputBudget (slack count : Nat) : Nat := slack + count + count / 6

abbrev tightOutput := outputBudget 3

/-- The writable output suffix excludes the loaded instruction bytes. -/
structure OutputExtent (base : Addr) (m : Memory) (dst : Addr) (capacity : Nat) : Prop where
  writable : ∀ offset width, offset + width ≤ capacity →
    m.canWrite (dst + BitVec.ofNat 64 offset) width = true
  outside : ∀ i < capacity, OutsideCode base (dst + BitVec.ofNat 64 i)

/-- A conservative instruction budget for the linked leaf. One
search-and-emission round costs at most 76 + 31n instructions and
strictly advances the pending position. The remaining terms include
the table clear, the initial search, the final literal and the return. -/
def retirementBound (inputSize : Nat) : Nat :=
  6236 + 21 * inputSize + (76 + 31 * inputSize) * inputSize

end Snappy.CompressBlock.ARM64
