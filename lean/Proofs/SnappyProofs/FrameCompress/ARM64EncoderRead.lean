import SnappyProofs.FrameCompress.ARM64ChunkWork
import SnappyProofs.CompressBlock.ARM64WrittenBytes
import SnappyProofs.CompressBlock.ARM64OutputFootprint

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.CompressBlock.ARM64 (callCount callOutput CallResult)

theorem encoder_readable {base : Addr} {s t : State} {count : Nat}
    {trace : List Snappy.CompressBlock.ARM64.Access}
    (run : Snappy.CompressBlock.ARM64.Invocation base s t count trace) (address : Addr) (size : Nat)
    (readable : s.mem.canRead address size = true) : t.mem.canRead address size = true := by
  unfold Memory.canRead at readable ⊢
  rw [allPerm_eq run.permissions]
  simp only [Bool.and_eq_true] at readable ⊢
  refine ⟨readable.1, ?_⟩
  have grants := readable.2
  clear readable
  induction size generalizing address with
  | zero => rfl
  | succ size ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at grants ⊢
    exact ⟨run.was_written address (.inr grants.1), ih _ grants.2⟩

theorem block_result_bound {s : Invocation} {cpu finish : State} {position width prefixLength : Nat}
    {bytes : ByteArray} {count : Nat} {trace : List Snappy.CompressBlock.ARM64.Access}
    (entry : Entry s) (ready : ChunkEncoderReady s cpu position width prefixLength)
    (result : CallResult (blockBase s.place.code) cpu finish bytes count trace) :
    bytes.size ≤ SnappyReference.blockBound width := by
  have bound := result.reference.1
  have dimensions := congrArg ByteArray.size (block_input_matches_chunk entry ready)
  rwa [dimensions, chunkBytes_size ready.fits] at bound

theorem encoder_bytes_readable {s : Invocation} {cpu finish : State} {position width prefixLength : Nat}
    {bytes : ByteArray} {count : Nat} {trace : List Snappy.CompressBlock.ARM64.Access}
    (entry : Entry s) (images : CalleeImages s.place s.cpu.mem)
    (ready : ChunkEncoderReady s cpu position width prefixLength)
    (result : CallResult (blockBase s.place.code) cpu finish bytes count trace)
    (offset size : Nat) (fits : offset + size ≤ bytes.size) :
    finish.mem.canRead (callOutput cpu + BitVec.ofNat 64 offset) size = true := by
  have legal := replay_block_grants entry images ready
  have sizeBound := block_result_bound entry ready result
  have capacityBound := scratch_fits ready.maximum
  have first := ready.preLength
  have required := ready.capacity
  apply canRead_of_points
  intro i within
  have alignment : callOutput cpu + BitVec.ofNat 64 offset + BitVec.ofNat 64 i =
      callOutput cpu + BitVec.ofNat 64 (offset + i) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [alignment]
  have occurred := result.output_written legal (i := offset + i) (by omega)
  have initialized := result.runs.was_written (callOutput cpu + BitVec.ofNat 64 (offset + i)) (.inl occurred)
  have allowed : finish.mem.allPerm (·.r) (callOutput cpu + BitVec.ofNat 64 (offset + i)) 1 = true := by
    rw [allPerm_eq result.runs.permissions, allPerm_eq ready.immutable.permissions, ready.initialOut,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    exact allPerm_slice entry.scratchRead (blockOffset + prefixLength + (offset + i)) 1 (by omega)
  unfold Memory.canRead
  simp [allowed, Memory.allNoLazyFree, initialized]

end Snappy.FrameCompress.ARM64
