import SnappyProofs.FrameCompress.ARM64EncoderSetup
import SnappyProofs.Crc32c.ARM64Public

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.CompressBlock.ARM64 (callSource callCount callOutput callInput spanBytes CallResult)
open EthLib.Base

theorem block_input_matches_chunk {s : Invocation} {cpu : State} {position width prefixLength : Nat}
    (entry : Entry s) (ready : ChunkEncoderReady s cpu position width prefixLength) :
    callInput cpu = chunkBytes s.place.input position width := by
  let bytes := chunkBytes s.place.input position width
  have size : bytes.size = width := chunkBytes_size ready.fits
  have content := (ready.immutable.source entry).payload position width
  have listLength : bytes.data.toList.length = width := by
    simpa only [Array.length_toList, ByteArray.size_data] using size
  have same : spanBytes cpu.mem (callSource cpu) (callCount cpu) = bytes.data.toList := by
    rw [ready.source, ready.count]
    apply List.ext_getElem
    · simpa [spanBytes] using listLength.symm
    · intro i left right
      simp only [spanBytes, List.getElem_ofFn]
      apply UInt8.eq_iff_toBitVec_eq.mpr
      simpa only [UInt8.toBitVec_ofBitVec] using content.readByte i right
  rw [callInput, same]
  exact ByteArray.ext (Array.toList_inj.mp List.toList_data_toByteArray)

/-- Compressed chunk bytes carry a pinned EthLib length preamble and a
checked invocation of the linked raw block compressor. -/
theorem encode_chunk {s : Invocation} {ready : State} {position width : Nat}
    (entry : Entry s) (images : CalleeImages s.place s.cpu.mem)
    (established : ChunkEncoderReady s ready position width (Snappy.FrameCompress.preamble width).length) :
    ∃ finish count trace encoded,
      Steps (program s.place.code) ready finish ∧
      CallResult (blockBase s.place.code) ready finish encoded count trace ∧ finish.pc = s.place.code + 252#64 ∧
      Snappy.FrameCompress.BlockEncoding (chunkBytes s.place.input position width).toList
        (Snappy.FrameCompress.preamble width ++ encoded.toList) := by
  have legal := replay_block_grants entry images established
  obtain ⟨finish, encoded, count, trace, result⟩ := Snappy.CompressBlock.ARM64.compress_call legal
  have pc := result.runs.returnsToLink.trans established.link
  have immutable := result.reference
  rw [block_input_matches_chunk entry established] at immutable
  have size := chunkBytes_size established.fits
  have encoding := Snappy.FrameCompress.block_with_preamble
    (by rw [size]; exact established.maximum) immutable
  rw [size] at encoding
  exact ⟨finish, count, trace, encoded, encoder_steps result, result, pc, encoding⟩

end Snappy.FrameCompress.ARM64
