import SnappyProofs.FrameUncompress.ARM64BlockCall
import SnappyProofs.FrameUncompress.ARM64CalleeTrace
import SnappyProofs.FrameUncompress.ARM64BlockReadable
import SnappyProofs.FrameUncompress.ARM64NativeTrace

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 23500
set_option maxHeartbeats 6500000

theorem blockSourceList {base : Addr} {s : State} {payload : List UInt8} (slot : BlockGrants base s)
    (size : payload.length = (elementCount s).toNat)
    (content : ∀ i (bound : i < payload.length),
      s.mem.read8 (elementAddress s + BitVec.ofNat 64 i) = (payload[i]'bound).toBitVec) :
    Snappy.UncompressBlock.ARM64.sourceBytes (blockState base s) = payload := by
  let live := blockState base s
  have layout := blockLayout base s
  unfold Snappy.UncompressBlock.ARM64.sourceBytes
  rw [layout.sourceSize, layout.sourceBase, ← size]
  apply List.ext_getElem
  · simp
  · intro i lhs rhs
    have valid : (blockSource s).valid := Nat.le_of_lt slot.sourceEnd
    have range := containsOffset valid (i := i) (width := 1) (by change i + 1 ≤ (elementCount s).toNat; omega) (by decide)
    have same := blockOutsideFrame (base := base) slot.frame
      (fun overlap => regionPointDisjoint slot.frameSource overlap range)
    change live.mem.cells (elementAddress s + BitVec.ofNat 64 i) =
      s.mem.cells (elementAddress s + BitVec.ofNat 64 i) at same
    simp only [List.getElem_map, List.getElem_range]
    apply UInt8.eq_iff_toBitVec_eq.mpr
    change live.mem.read8 (elementAddress s + BitVec.ofNat 64 i) = _
    rw [Memory.read8, same]
    exact content i rhs

structure BlockReplay (origin : Invocation) (before final : State) (trace blockTrace : List Access) : Prop where
  setup : WrapperSteps origin.code (blockSetupRows before) before (blockState origin.code before)
  input : Snappy.UncompressBlock.ARM64.CallEntry (blockState origin.code before)
  completed : ∃ steps, Snappy.UncompressBlock.ARM64.CompletedRun (blockState origin.code before) final steps blockTrace
  observed : trace = NativeTrace (blockSetupRows before) ++ blockTrace

theorem invokeChunkBlock (verified : CalleeProofs) {origin : Invocation} {s : State}
    (entry : Entry origin) (image : Loaded origin.code s.mem) (running : s.status = .Running)
    (pc : s.pc = origin.code + 328#64) (aligned : s.spAligned = true)
    (inputStart : s.mem.canRead (s.sp + 96#64) 8 = true) (inputCount : s.mem.canRead (s.sp + 104#64) 8 = true)
    (writable : StackWritable s.mem s.sp) (apart : StackCodeSeparate origin.code s.sp)
    (grants : BlockGrants origin.code s) :
    ∃ final count trace blockTrace,
      ActualPath origin count trace s final ∧
      count ≤ (6 * (s.readReg64 .x4).toNat + 500) * (elementCount s).toNat + 20 ∧
      final.pc = origin.code + 364#64 ∧
      Snappy.UncompressBlock.ARM64.returnedReference (blockState origin.code s) final ∧
      Snappy.UncompressBlock.ARM64.OwnedTrace (blockState origin.code s) [] blockTrace ∧
      Snappy.UncompressBlock.ARM64.CellsUnchangedOutsideOutput (blockState origin.code s) final ∧
      Snappy.UncompressBlock.ARM64.PreservesAbi (blockState origin.code s) final ∧
      Snappy.UncompressBlock.ARM64.PermissionsUnchanged (blockState origin.code s) final ∧
      (∀ a n, (blockState origin.code s).mem.canRead a n = true → final.mem.canRead a n = true) ∧
      BlockReplay origin s final trace blockTrace := by
  obtain ⟨setup, stableCode⟩ :=
    prepareCompressedBlock image running pc aligned inputStart inputCount writable apart
  have shape := blockLayout origin.code s
  have typed := frameBlockEntry running grants stableCode
  obtain ⟨final, steps, accesses, _, returned, bounded, reference, owned, frame, registers, _, permissions⟩ :=
    Block.invoke (base := origin.code) verified typed
  have execution := (wrapperNativePath entry setup).append (blockPath entry returned.1)
  refine ⟨final, _, _, accesses, execution, ?_, returned.2.trans shape.returnLink, reference,
    owned, frame, registers, permissions, blockKeepsReadable returned.1, ⟨setup, typed, ⟨steps, returned⟩, rfl⟩⟩
  change 9 + steps ≤ _
  rw [shape.sourceSize, shape.outputSize] at bounded
  omega

end Snappy.FrameUncompress.ARM64
