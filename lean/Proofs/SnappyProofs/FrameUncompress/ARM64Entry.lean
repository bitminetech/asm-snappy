import SnappyProofs.FrameUncompress.ARM64Stack
import SnappyProofs.UncompressBlock.ARM64Expected
import SnappyProofs.ReadLength.ARM64Footprint
import SnappyProofs.Crc32c.ARM64Expected

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region Access containsOffset)

structure Invocation where
  code : Addr
  stack : Addr
  input : Addr
  data : Addr
  wanted : Addr
  output : Addr
  consumed : Addr
  bytes : ByteArray
  length : Nat
  capacity : Nat
  cpu : State

def wrapperRegion (s : Invocation) : Region := ⟨s.code, 576⟩
def readerRegion (s : Invocation) : Region := ⟨readerBase s.code, 96⟩
def blockRegion (s : Invocation) : Region := ⟨blockBase s.code, 380⟩
def checksumRegion (s : Invocation) : Region := ⟨crcBase s.code, 80⟩
def tableRegion (s : Invocation) : Region :=
  ⟨crcBase s.code + BitVec.ofNat 64 Snappy.Crc32c.ARM64.tableOffset, 1024⟩

def frameRegion (s : Invocation) : Region := ⟨s.stack - 144#64, 144⟩
def inputRegion (s : Invocation) : Region := ⟨s.input, 24⟩
def dataRegion (s : Invocation) : Region := ⟨s.data, s.bytes.size⟩
def requestedRegion (s : Invocation) : Region := ⟨s.wanted, 8⟩
def outputRegion (s : Invocation) : Region := ⟨s.output, max 8 s.capacity⟩
def consumedRegion (s : Invocation) : Region := ⟨s.consumed, 8⟩

def codeRegions (s : Invocation) : List Region :=
  [wrapperRegion s, readerRegion s, blockRegion s, checksumRegion s]
def borrowedRegions (s : Invocation) : List Region :=
  [inputRegion s, dataRegion s, requestedRegion s, tableRegion s]
def mutableRegions (s : Invocation) : List Region :=
  [frameRegion s, outputRegion s, consumedRegion s]

def EndRepresentable (region : Region) : Prop := region.base.toNat + region.size < 2 ^ 64

def ReadGrant (memory : Memory) (region : Region) : Prop :=
  ∀ a n, 0 < n → region.contains ⟨a, n⟩ → memory.canRead a n = true

def WriteGrant (memory : Memory) (region : Region) : Prop :=
  ∀ a n, 0 < n → region.contains ⟨a, n⟩ → memory.canWrite a n = true

structure CodeImages (s : Invocation) (memory : Memory) : Prop where
  wrapper : Loaded s.code memory
  reader : Snappy.ReadLength.ARM64.HasImage (readerBase s.code) memory
  block : Snappy.UncompressBlock.ARM64.ImageLoaded (blockBase s.code) memory
  checksum : Snappy.Crc32c.ARM64.ImageLoaded (crcBase s.code) memory

/-- Native callers supply the borrowed framed stream, requested length,
writable outputs, and separate frame. The bytes in the framed stream can
include a partial header or chunk, invalid elements, and incorrect checksums. -/
structure Entry (s : Invocation) : Prop where
  loaded : CodeImages s s.cpu.mem
  valid : ∀ region ∈ codeRegions s ++ borrowedRegions s ++ mutableRegions s, region.valid
  dataEnd : EndRepresentable (dataRegion s)
  outputEnd : EndRepresentable (outputRegion s)
  codeSeparate : (codeRegions s).Pairwise Region.disjoint
  writesSeparate : ∀ region ∈ mutableRegions s, ∀ other ∈ codeRegions s ++ borrowedRegions s,
    region.disjoint other
  mutableSeparate : (mutableRegions s).Pairwise Region.disjoint
  read : ∀ region ∈ borrowedRegions s ++ [frameRegion s, outputRegion s], ReadGrant s.cpu.mem region
  write : ∀ region ∈ mutableRegions s, WriteGrant s.cpu.mem region
  initialPC : s.cpu.pc = s.code
  running : s.cpu.status = .Running
  initialSP : s.cpu.sp = s.stack
  spAligned : s.stack.toNat % 16 = 0
  spRoom : 144 ≤ s.stack.toNat
  outsideReturn : ∀ region ∈ codeRegions s, ¬region.contains ⟨s.cpu.readReg64 .lr, 1⟩
  inputArg : s.cpu.readReg64 .x0 = s.input
  lengthArg : s.cpu.readReg64 .x1 = s.wanted
  outputArg : s.cpu.readReg64 .x2 = s.output
  consumedArg : s.cpu.readReg64 .x3 = s.consumed
  inputOffset : s.input + s.cpu.mem.read64 (s.input + 8#64) = s.data
  inputCount : (s.cpu.mem.read64 (s.input + 16#64)).toNat = s.bytes.size
  requested : (s.cpu.mem.read64 s.wanted).toNat = s.length
  sizeWord : (s.cpu.mem.read64 s.output).toNat = s.capacity
  stream : ∀ i (inside : i < s.bytes.size),
    s.cpu.mem.read8 (s.data + BitVec.ofNat 64 i) = (s.bytes[i]'inside).toBitVec

theorem frameWindow {s : Invocation} (entry : Entry s) {offset n : Nat} (inside : offset + n ≤ 144)
    (positive : 0 < n) :
    (frameRegion s).contains ⟨(frameRegion s).base + BitVec.ofNat 64 offset, n⟩ :=
  containsOffset (entry.valid (frameRegion s) (by simp [mutableRegions])) inside positive

theorem initialFrameWrites {s : Invocation} (entry : Entry s) :
    StackWritable s.cpu.mem (frameRegion s).base := by
  intro offset fits
  exact entry.write (frameRegion s) (by simp [mutableRegions]) _ _ (by decide) (frameWindow entry fits (by decide))

theorem initialFrameNat {s : Invocation} (entry : Entry s) :
    (frameRegion s).base.toNat = s.stack.toNat - 144 := by
  change (s.stack - 144#64).toNat = _
  exact BitVec.toNat_sub_of_le (show (144#64).toNat ≤ s.stack.toNat from entry.spRoom)

end Snappy.FrameUncompress.ARM64
