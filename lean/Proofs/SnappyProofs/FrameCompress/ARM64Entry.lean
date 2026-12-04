import SnappyProofs.FrameCompress.ARM64Path
import SnappyProofs.FrameCompress.ARM64Bounds
import SnappyProofs.ReadLength.ARM64Contract

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region)
open Snappy.UncompressBlock.ARM64 (Access)

structure Placement where
  code : Addr
  sourceHeader : Addr
  source : Region
  scratch : Region
  target : Region
  scratchCapacity : Nat
  outputCapacity : Nat
  input : ByteArray

structure Invocation where
  place : Placement
  cpu : State

def wrapperRegion (p : Placement) : Region := ⟨p.code, 480⟩
def crcRegion (p : Placement) : Region := ⟨crcBase p.code, 80⟩
def blockRegion (p : Placement) : Region := ⟨blockBase p.code, 824⟩
def crcTableRegion (p : Placement) : Region := ⟨p.code + 1056#64, 1024⟩

def stackFloor (s : State) : Addr := s.sp - 128#64
def frameRegion (s : Invocation) : Region := ⟨stackFloor s.cpu, 128⟩

def inputHeader (p : Placement) : Region := ⟨p.sourceHeader, 24⟩
def executable (p : Placement) : List Region := [wrapperRegion p, crcRegion p, blockRegion p]
def borrowed (p : Placement) : List Region := executable p ++ [crcTableRegion p, inputHeader p, p.source]

/-- The native loader admits a contiguous ordinary userspace extent. Linux's
52-bit process mappings, Windows's 128 TiB userspace and macOS ARM64's VM
map all lie inside this conservative address-space size. -/
def SupportedExtent (r : Region) : Prop := r.base.toNat + r.size ≤ 2 ^ 56

structure Entry (s : Invocation) : Prop where
  running : s.cpu.status = .Running
  pc : s.cpu.pc = s.place.code
  image : Loaded s.place.code s.cpu.mem
  stackAligned : s.cpu.sp.toNat % 16 = 0
  frameAboveZero : 128#64 ≤ s.cpu.sp
  linkAligned : (s.cpu.readReg64 .lr).toNat % 4 = 0
  linkExecutable : s.cpu.mem.canExec (s.cpu.readReg64 .lr) 4 = true
  linkOutside : ∀ r ∈ executable s.place, ¬r.contains ⟨s.cpu.readReg64 .lr, 1⟩
  mapped : ∀ r ∈ borrowed s.place ++ [s.place.scratch, s.place.target, frameRegion s], SupportedExtent r
  stackSeparate : ∀ r ∈ borrowed s.place ++ [s.place.scratch, s.place.target], (frameRegion s).disjoint r
  scratchSeparate : ∀ r ∈ borrowed s.place ++ [s.place.target], s.place.scratch.disjoint r
  targetSeparate : ∀ r ∈ borrowed s.place, s.place.target.disjoint r
  inputArgument : s.cpu.readReg64 .x0 = s.place.sourceHeader
  scratchArgument : s.cpu.readReg64 .x1 = s.place.scratch.base
  targetArgument : s.cpu.readReg64 .x2 = s.place.target.base
  scratchAligned : s.place.scratch.base.toNat % 8 = 0
  headerAligned : s.place.sourceHeader.toNat % 8 = 0
  targetAligned : s.place.target.base.toNat % 8 = 0
  offsetReadable : s.cpu.mem.canRead (s.place.sourceHeader + 8#64) 8 = true
  countReadable : s.cpu.mem.canRead (s.place.sourceHeader + 16#64) 8 = true
  scratchHeaderSpace : 8 ≤ s.place.scratch.size
  targetHeaderSpace : 8 ≤ s.place.target.size
  scratchHeader : s.cpu.mem.canRead s.place.scratch.base 8 = true
  targetHeader : s.cpu.mem.canRead s.place.target.base 8 = true
  sourcePointer : s.place.sourceHeader + s.cpu.mem.read64 (s.place.sourceHeader + 8#64) = s.place.source.base
  sourceCount : (s.cpu.mem.read64 (s.place.sourceHeader + 16#64)).toNat = s.place.input.size
  scratchCount : (s.cpu.mem.read64 s.place.scratch.base).toNat = s.place.scratchCapacity
  targetCount : (s.cpu.mem.read64 s.place.target.base).toNat = s.place.outputCapacity
  inputFits : s.place.input.size ≤ s.place.source.size
  scratchFits : s.place.scratchCapacity ≤ s.place.scratch.size
  capacityFits : s.place.outputCapacity ≤ s.place.target.size
  data : ∀ index b, s.place.input.toList[index]? = some b →
    let address := s.place.source.base + BitVec.ofNat 64 index
    s.cpu.mem.canRead address 1 = true ∧ s.cpu.mem.read8 address = b.toBitVec
  scratchRead : s.cpu.mem.allPerm (·.r) s.place.scratch.base s.place.scratchCapacity = true
  scratchWrite : s.cpu.mem.canWrite s.place.scratch.base s.place.scratchCapacity = true
  outputWrite : s.cpu.mem.canWrite s.place.target.base s.place.outputCapacity = true
  stackWrite : ∀ i, i + 8 ≤ 128 → s.cpu.mem.canWrite (stackFloor s.cpu + BitVec.ofNat 64 i) 8 = true
  stackRead : ∀ i, i + 8 ≤ 128 → s.cpu.mem.canRead (stackFloor s.cpu + BitVec.ofNat 64 i) 8 = true

theorem Entry.input_size {s : Invocation} (entry : Entry s) : s.place.input.size < 2 ^ 56 := by
  have region := entry.mapped s.place.source (by simp [borrowed])
  have bound := entry.inputFits
  have physicallyNonempty : 0 < s.place.source.base.toNat ∨ s.place.source.base.toNat = 0 := by omega
  rcases physicallyNonempty with positive | zero
  · unfold SupportedExtent at region
    omega
  · have nonoverlap := entry.scratchSeparate s.place.source (by simp [borrowed])
    unfold SupportedExtent at region
    have scratch := entry.mapped s.place.scratch (by simp)
    unfold SupportedExtent at scratch
    have header := entry.scratchHeaderSpace
    unfold Region.disjoint at nonoverlap
    rcases nonoverlap with emptyScratch | emptyInput | before | after <;> omega

theorem Entry.frame_bound {s : Invocation} (entry : Entry s) :
    limitWord (BitVec.ofNat 64 s.place.input.size) =
      BitVec.ofNat 64 (SnappyReference.frameBound s.place.input.size) :=
  limitWord_eq entry.input_size

theorem Entry.output_body {s : Invocation} (entry : Entry s) (capacity : 24 ≤ s.place.outputCapacity) :
    s.place.target.base.toNat + 24 + (s.place.outputCapacity - 24) ≤ 2 ^ 56 := by
  have target := entry.mapped s.place.target (by simp)
  unfold SupportedExtent at target
  have fits := entry.capacityFits
  omega

end Snappy.FrameCompress.ARM64
