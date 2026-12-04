import SnappyProofs.Compress.ARM64Path
import SnappyProofs.Compress.ARM64Budget
import SnappyProofs.ReadLength.ARM64Contract
import SnappyProofs.CompressBlock.ARM64CallSpec
import SnappyProofs.GetUncompressedLength.ARM64Stack

namespace Snappy.Compress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region)
open Snappy.GetUncompressedLength.ARM64 (stackBase StackWritable StackReadable)

structure Placement where
  sourceHeader : Addr
  source : Region
  scratch : Region
  target : Region
  input : ByteArray
  scratchCapacity : Nat
  outputCapacity : Nat

structure Invocation where
  place : Placement
  cpu : State

def wrapperRegion (s : Invocation) : Region :=
  ⟨s.cpu.pc, 4 * Image.arm64Words.length⟩

def blockRegion (s : Invocation) : Region :=
  ⟨blockBase s.cpu.pc, 4 * Snappy.CompressBlock.Image.arm64Words.length⟩

def frameRegion (s : Invocation) : Region := ⟨stackBase s.cpu, 128⟩

def inputHeader (p : Placement) : Region := ⟨p.sourceHeader, 24⟩

def borrowed (s : Invocation) : List Region :=
  [wrapperRegion s, blockRegion s, inputHeader s.place, s.place.source]

def exclusivelyOwned (s : Invocation) : List Region :=
  [frameRegion s, s.place.scratch, s.place.target]

/-- Writable output and temporary work space are caller-owned extents.
Both size words and the input descriptor are public and readable before
the first gate. Payload grants support every in-range width used by the
linked block compressor. -/
structure Entry (s : Invocation) : Prop where
  running : s.cpu.status = .Running
  wrappers : Loaded s.cpu.pc s.cpu.mem
  blocks : Snappy.CompressBlock.ARM64.HasImage (blockBase s.cpu.pc) s.cpu.mem
  stackAligned : s.cpu.spAligned = true
  frameAboveZero : 128#64 ≤ s.cpu.sp
  returnOutside : ¬ CodePC s.cpu.pc (s.cpu.readReg64 .lr)
  mapped : ∀ region ∈ borrowed s ++ exclusivelyOwned s, region.valid
  codeSeparate : (wrapperRegion s).disjoint (blockRegion s)
  stackSeparate : ∀ region ∈ borrowed s ++ [s.place.scratch, s.place.target], (frameRegion s).disjoint region
  scratchSeparate : ∀ region ∈ borrowed s ++ [s.place.target], s.place.scratch.disjoint region
  outputSeparate : ∀ region ∈ borrowed s, s.place.target.disjoint region
  inputArgument : s.cpu.readReg64 .x0 = s.place.sourceHeader
  scratchArgument : s.cpu.readReg64 .x1 = s.place.scratch.base
  outputArgument : s.cpu.readReg64 .x2 = s.place.target.base
  offsetReadable : s.cpu.mem.canRead (s.place.sourceHeader + 8#64) 8 = true
  countReadable : s.cpu.mem.canRead (s.place.sourceHeader + 16#64) 8 = true
  scratchHeaderSpace : 8 ≤ s.place.scratch.size
  outputHeaderSpace : 8 ≤ s.place.target.size
  scratchHeader : s.cpu.mem.canRead s.place.scratch.base 8 = true
  targetHeader : s.cpu.mem.canRead s.place.target.base 8 = true
  sourcePointer : s.place.sourceHeader + s.cpu.mem.read64 (s.place.sourceHeader + 8#64) = s.place.source.base
  sourceCount : (s.cpu.mem.read64 (s.place.sourceHeader + 16#64)).toNat = s.place.input.size
  scratchCount : (s.cpu.mem.read64 s.place.scratch.base).toNat = s.place.scratchCapacity
  targetCount : (s.cpu.mem.read64 s.place.target.base).toNat = s.place.outputCapacity
  inputFits : s.place.input.size ≤ s.place.source.size
  scratchBelowTop : s.place.scratch.base.toNat + s.place.scratch.size < 2 ^ 64
  scratchFits : s.place.scratchCapacity ≤ s.place.scratch.size
  capacityFits : s.place.outputCapacity ≤ s.place.target.size
  sourceRead : ∀ offset bytes, offset + bytes ≤ s.place.input.size →
    s.cpu.mem.canRead (s.place.source.base + BitVec.ofNat 64 offset) bytes = true
  sourceData : Snappy.CompressBlock.ARM64.spanBytes s.cpu.mem s.place.source.base s.place.input.size =
    s.place.input.toList
  scratchRead : s.cpu.mem.allPerm (·.r) s.place.scratch.base s.place.scratchCapacity = true
  scratchWrite : ∀ offset width, 8 ≤ offset → offset + width ≤ s.place.scratchCapacity →
    s.cpu.mem.canWrite (s.place.scratch.base + BitVec.ofNat 64 offset) width = true
  outputWrite : ∀ offset width, 8 ≤ offset → offset + width ≤ s.place.outputCapacity →
    s.cpu.mem.canWrite (s.place.target.base + BitVec.ofNat 64 offset) width = true
  stackWrite : StackWritable s.cpu.mem (frameRegion s).base
  stackRead : StackReadable s.cpu.mem (frameRegion s).base

def refusal (p : Placement) : Option SnappyReference.Refusal :=
  if EthLib.Networking.Snappy.maxUncompressedLength < p.input.size then some .tooLarge
  else if p.scratchCapacity < 32776 ∨
      p.outputCapacity < SnappyReference.byteListHeaderSize + SnappyReference.blockBound p.input.size
    then some .bufferTooSmall
  else none

theorem return_block {s : Invocation} :
    ∀ i : Fin Snappy.CompressBlock.Image.arm64Words.length,
      s.cpu.pc + 208#64 ≠ blockBase s.cpu.pc + BitVec.ofNat 64 (4 * i.val) := by
  intro i both
  have range : i.val < 206 := i.isLt
  have same : 1120#64 = BitVec.ofNat 64 (4 * i.val) := by
    apply (BitVec.add_right_inj (blockBase s.cpu.pc)).mp
    calc
      blockBase s.cpu.pc + 1120#64 = s.cpu.pc + 208#64 := by
        unfold blockBase
        bv_omega
      _ = _ := both
  have count := congrArg BitVec.toNat same
  change 1120 = 4 * i.val % 2 ^ 64 at count
  rw [Nat.mod_eq_of_lt (by omega)] at count
  omega

end Snappy.Compress.ARM64
