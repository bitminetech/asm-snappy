import EthLib.Networking.Snappy.FrameEncode
import SnappyProofs.FrameCompressSize
import SnappyReference.Frame

namespace Snappy.FrameCompressSize

open EthLib.Networking.Snappy

private theorem uncompressedChunk_length (data : List UInt8) :
    (uncompressedChunk data).length = data.length + 8 := by
  simp only [uncompressedChunk, List.length_cons, List.length_append, Vector.length_toList]
  omega

private theorem dataChunk_length_le (data : List UInt8) :
    (dataChunk data).length ≤ data.length + 8 := by
  unfold dataChunk
  split
  next compressed =>
    rw [uncompressedChunk_length] at compressed
    omega
  next =>
    simp only [uncompressedChunk_length, Nat.le_refl]

private theorem encodeChunks_length_le (chunk : List UInt8 → List UInt8)
    (chunkBound : ∀ data, (chunk data).length ≤ data.length + 8)
    (fuel : Nat) (data : List UInt8) :
    (encodeChunks chunk data fuel).length ≤
      data.length + 8 * ((data.length + 65535) / 65536) := by
  induction fuel generalizing data with
  | zero =>
    cases data <;> simp [encodeChunks]
  | succ fuel ih =>
    cases data with
    | nil => simp [encodeChunks]
    | cons head tail =>
      rw [encodeChunks, List.length_append]
      have first := chunkBound ((head :: tail).take maxChunkLength)
      have remaining := ih ((head :: tail).drop maxChunkLength)
      rw [List.length_take] at first
      rw [List.length_drop] at remaining
      unfold maxChunkLength at first remaining ⊢
      simp only [List.length_cons] at first remaining ⊢
      by_cases short : tail.length + 1 ≤ 65536
      · rw [Nat.min_eq_right short] at first
        omega
      · rw [Nat.min_eq_left (by omega)] at first
        omega

/-- The checked sizing formula reserves enough room for the portable header
and the imported encoder's framed bytes for every possible payload. -/
theorem ethLib_encodeFrames_fits (data : ByteArray) :
    24 + (encodeFrames data).size ≤ requiredBytes data.size := by
  have h := encodeChunks_length_le dataChunk dataChunk_length_le data.size data.data.toList
  change 24 + (streamIdentifier ++ encodeChunks dataChunk data.data.toList data.size).toArray.size
    ≤ requiredBytes data.size
  simp only [List.size_toArray, List.length_append, Array.length_toList] at h ⊢
  have stream : streamIdentifier.length = 10 := rfl
  rw [stream]
  unfold requiredBytes
  change (encodeChunks dataChunk data.data.toList data.size).length ≤
    data.size + 8 * ((data.size + 65535) / 65536) at h
  omega

theorem requiredBytes_eq_frameBound (count : Nat) :
    requiredBytes count = SnappyReference.byteListHeaderSize + SnappyReference.frameBound count := by
  have stream : streamIdentifier.length = 10 := rfl
  simp only [requiredBytes, SnappyReference.frameBound, SnappyReference.frameDataChunkCount,
    SnappyReference.byteListHeaderSize, maxChunkLength, stream]
  rw [show count + 65536 - 1 = count + 65535 by omega]
  omega

/-- Architecture-independent reference correspondence for the checked arithmetic. -/
theorem checkedWords_agrees_with_reference (count : BitVec 64) :
    (match (checkedWords carry count).map BitVec.toNat with
      | some size => .ok size
      | none => .error .tooLarge) =
      SnappyReference.frameCompressSize count.toNat := by
  rw [checkedWords_correct, requiredBytes_eq_frameBound]
  unfold SnappyReference.frameCompressSize
  by_cases fits : SnappyReference.byteListHeaderSize + SnappyReference.frameBound count.toNat < 2 ^ 64 <;>
    simp [fits]

end Snappy.FrameCompressSize
