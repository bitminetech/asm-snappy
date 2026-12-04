import SnappyProofs.Uncompress.ARM64Arguments
import SnappyProofs.Uncompress.ARM64Callees
import SnappyProofs.GetUncompressedLength.ARM64Invocation

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region Placement CallState)
open Snappy.GetUncompressedLength.ARM64 (stackBase StackReadable StackWritable prelude disjointOffsets)
open SnappyProofs.ARM64Memory

structure Invocation where
  cpu : State
  inputHeader : Addr
  input : Region
  outputBase : Addr
  outputExtent : Nat
  capacity : Nat
  bytes : ByteArray

def wrapperRegion (s : Invocation) : Region := ⟨s.cpu.pc, 4 * Image.arm64Words.length⟩
def readerRegion (s : Invocation) : Region := ⟨readerBase s.cpu.pc, 96⟩
def decoderRegion (s : Invocation) : Region := ⟨blockBase s.cpu.pc, 380⟩
def frameRegion (s : Invocation) : Region := ⟨stackBase s.cpu, 128⟩
def inputHeaderRegion (s : Invocation) : Region := ⟨s.inputHeader, 24⟩
def outputRegion (s : Invocation) : Region := ⟨s.outputBase, s.outputExtent⟩

def callerAddresses (s : Invocation) : WrapperAddresses :=
  ⟨s.cpu.sp, (frameRegion s).base, s.inputHeader, s.outputBase⟩

def immutableRegions (s : Invocation) : List Region :=
  [wrapperRegion s, readerRegion s, decoderRegion s, inputHeaderRegion s, s.input]

structure Entry (s : Invocation) : Prop where
  running : s.cpu.status = .Running
  frameAligned : s.cpu.sp.toNat % 16 = 0
  frameAboveZero : 128#64 ≤ s.cpu.sp
  entryLink : (s.cpu.readReg64 .lr).toNat % 4 = 0
  linkExec : s.cpu.mem.canExec (s.cpu.readReg64 .lr) 4 = true
  linkOutside : ∀ region ∈ [wrapperRegion s, readerRegion s, decoderRegion s],
    ¬ region.contains ⟨s.cpu.readReg64 .lr, 4⟩
  wrapperImage : Loaded s.cpu.pc s.cpu.mem
  readerImage : Snappy.ReadLength.ARM64.HasImage (readerBase s.cpu.pc) s.cpu.mem
  decoderImage : Snappy.UncompressBlock.ARM64.ImageLoaded (blockBase s.cpu.pc) s.cpu.mem
  valid : ∀ region ∈ immutableRegions s ++ [frameRegion s, outputRegion s], region.valid
  stackSeparate : ∀ region ∈ immutableRegions s ++ [outputRegion s], (frameRegion s).disjoint region
  outputSeparate : ∀ region ∈ immutableRegions s, (outputRegion s).disjoint region
  inputPointer : s.cpu.readReg64 .x0 = s.inputHeader
  outputPointer : s.cpu.readReg64 .x1 = s.outputBase
  inputAligned : s.inputHeader.toNat % 8 = 0
  outputAligned : s.outputBase.toNat % 8 = 0
  headerReadOffset : s.cpu.mem.canRead (s.inputHeader + 8#64) 8 = true
  headerReadCount : s.cpu.mem.canRead (s.inputHeader + 16#64) 8 = true
  outputCapacityPermission : s.cpu.mem.canRead s.outputBase 8 = true
  physicalOutputAtLeastWord : 8 ≤ s.outputExtent
  capacityWord : (s.cpu.mem.read64 s.outputBase).toNat = s.capacity
  capacityFits : s.capacity ≤ s.outputExtent
  outputNoWrap : s.outputBase.toNat + s.capacity < 2 ^ 64
  payload : s.inputHeader + s.cpu.mem.read64 (s.inputHeader + 8#64) = s.input.base
  count : (s.cpu.mem.read64 (s.inputHeader + 16#64)).toNat = s.bytes.size
  countFits : s.bytes.size ≤ s.input.size
  inputNoWrap : s.input.base.toNat + s.bytes.size < 2 ^ 64
  data : ∀ j b, s.bytes.toList[j]? = some b →
    let address := s.input.base + BitVec.ofNat 64 j
    s.cpu.mem.canRead address 1 = true ∧ s.cpu.mem.read8 address = b.toBitVec
  writeOutput : s.cpu.mem.canWrite s.outputBase s.capacity = true
  readOutput : s.cpu.mem.allPerm (·.r) s.outputBase s.capacity = true
  frameWrite : StackWritable s.cpu.mem (stackBase s.cpu)
  frameRead : StackReadable s.cpu.mem (stackBase s.cpu)

def readerSpan (s : Invocation) : Region := ⟨(frameRegion s).base + 96#64, 16⟩
def readerResult (s : Invocation) : Region := ⟨(frameRegion s).base + 112#64, 16⟩

def readerPlacement (s : Invocation) : Placement :=
  ⟨readerBase s.cpu.pc, readerSpan s, s.input, readerResult s, s.bytes.toList⟩

def readerStart (s : Invocation) : CallState :=
  ⟨readerPlacement s, calledReader s.cpu.pc (prelude s.cpu)⟩

theorem stack_code_separate {s : Invocation} (entry : Entry s) :
    StackCodeSeparate s.cpu.pc (stackBase s.cpu) := by
  intro site lane laneFits byte byteFits
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have stackValid := entry.valid (frameRegion s) (by simp)
  have codeValid := entry.valid (wrapperRegion s) (by simp [immutableRegions])
  have separate := entry.stackSeparate (wrapperRegion s) (by simp [immutableRegions])
  exact Ne.symm (disjointOffsets stackValid codeValid separate (i := byte)
    (j := 4 * site.val + lane) byteFits (by
      change 4 * site.val + lane < 4 * Image.arm64Words.length
      have bound := site.isLt
      omega))

theorem initial_frame_aligned {s : Invocation} (entry : Entry s) :
    ((stackBase s.cpu) &&& 15#64) = 0#64 := by
  apply Snappy.GetUncompressedLength.ARM64.mask_aligned
  rw [stackBase, BitVec.toNat_sub_of_le entry.frameAboveZero]
  have aligned := entry.frameAligned
  change (s.cpu.sp.toNat - 128) % 16 = 0
  omega

theorem replay_prologue_shape {s : Invocation} (entry : Entry s) :
    Shaped s.cpu.pc (callerAddresses s) [0, 1, 2, 3, 4, 5, 6] s.cpu (prelude s.cpu) ∧
      Loaded s.cpu.pc (prelude s.cpu).mem := by
  have aligned : s.cpu.spAligned = true := by
    simp [State.spAligned, Snappy.GetUncompressedLength.ARM64.mask_aligned _ entry.frameAligned]
  exact replay_shaped_prelude entry.wrapperImage entry.running rfl aligned (initial_frame_aligned entry)
    (stack_code_separate entry) entry.frameWrite rfl rfl

theorem replay_prologue {s : Invocation} (entry : Entry s) :
    ∃ events, WrapperSteps s.cpu.pc 7 events s.cpu (prelude s.cpu) ∧ Loaded s.cpu.pc (prelude s.cpu).mem := by
  have aligned : s.cpu.spAligned = true := by
    simp [State.spAligned, Snappy.GetUncompressedLength.ARM64.mask_aligned _ entry.frameAligned]
  exact replay_prelude entry.wrapperImage entry.running rfl aligned (initial_frame_aligned entry)
    (stack_code_separate entry) entry.frameWrite

end Snappy.Uncompress.ARM64
