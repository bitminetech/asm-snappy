import EthLib.Base.Proofs.ByteOrder
import SnappyReference.Frame

namespace Snappy.FrameCompress

open EthLib.Networking.Snappy
open EthLib.Base

def checksumBytes (data : List UInt8) : List UInt8 :=
  (ByteOrder.toLE 4 (maskedCrc ⟨data.toArray⟩).toNat).toList

def wrapChunk (tag : UInt8) (body : List UInt8) : List UInt8 :=
  tag :: (ByteOrder.toLE 3 body.length).toList ++ body

def rawChunk (data : List UInt8) : List UInt8 :=
  wrapChunk uncompressedType (checksumBytes data ++ data)

def encodedChunk (data block : List UInt8) : List UInt8 :=
  wrapChunk compressedType (checksumBytes data ++ block)

def selectedChunk (data block : List UInt8) : List UInt8 :=
  if block.length < data.length - data.length / 8 then encodedChunk data block else rawChunk data

@[simp] theorem checksum_length (data : List UInt8) : (checksumBytes data).length = 4 := by
  simp [checksumBytes]

private theorem checksum_decodes (data : List UInt8) : verifyChecksum (checksumBytes data) data = .ok data := by
  have size := (maskedCrc ⟨data.toArray⟩).toBitVec.isLt
  have modulo : (maskedCrc ⟨data.toArray⟩).toNat < 256 ^ 4 := size
  have asNumber :
      ByteOrder.ofLE (checksumBytes data).toArray.toVector = (maskedCrc ⟨data.toArray⟩).toNat := by
    rw [ByteOrder.ofLE_toVector, checksumBytes, ByteOrder.foldr_toLE, Nat.mod_eq_of_lt modulo]
  unfold verifyChecksum
  rw [asNumber, UInt32.ofNat_toNat]
  have check : (maskedCrc ⟨data.toArray⟩ == maskedCrc ⟨data.toArray⟩) = true :=
    beq_self_eq_true _
  dsimp only
  rw [check]
  rfl

theorem readWrapped (tag : UInt8) (body payload tail : List UInt8) (within : body.length < 256 ^ 3)
    (valid : decodeChunk tag body = .ok payload) : readChunk (wrapChunk tag body ++ tail) = .ok (payload, tail) := by
  let length := ByteOrder.toLE 3 body.length
  have lengthSize : length.toList.length = 3 := by simp
  have headerCase : ∃ a b c, length.toList = [a, b, c] := by
    cases h : length.toList with
    | nil => simp [h] at lengthSize
    | cons a t =>
      cases t with
      | nil => simp [h] at lengthSize
      | cons b u =>
        cases u with
        | nil => simp [h] at lengthSize
        | cons c v =>
          have empty : v.length = 0 := by
            rw [h] at lengthSize
            simp only [List.length_cons] at lengthSize
            omega
          cases List.length_eq_zero_iff.mp empty
          exact ⟨a, b, c, rfl⟩
  obtain ⟨a, b, c, bytes⟩ := headerCase
  have numerical : ByteOrder.ofLE #v[a, b, c] = body.length := by
    have vector : #v[a, b, c] = length := Vector.toList_inj.mp bytes.symm
    rw [vector]
    exact (ByteOrder.ofLE_toLE ..).trans (Nat.mod_eq_of_lt within)
  unfold wrapChunk
  change readChunk ((tag :: length.toList ++ body) ++ tail) = _
  rw [bytes]
  simp only [List.cons_append, List.nil_append, readChunk, numerical]
  have fits : ¬body.length + tail.length < body.length := by omega
  simp [fits, valid, Except.map]

@[simp] theorem rawBody_length (data : List UInt8) :
    (checksumBytes data ++ data).length = data.length + 4 := by simp [Nat.add_comm]

private theorem checksum_split (data payload : List UInt8) :
    (checksumBytes data ++ payload).take 4 = checksumBytes data ∧
      (checksumBytes data ++ payload).drop 4 = payload := by
  have size := checksum_length data
  constructor
  · rw [← size]
    simp
  · rw [← size]
    simp

theorem raw_read (data tail : List UInt8) (sized : data.length ≤ maxChunkLength) :
    readChunk (rawChunk data ++ tail) = .ok (data, tail) := by
  apply readWrapped
  · have reduced : data.length ≤ 65536 := sized
    simp only [rawBody_length]
    omega
  · obtain ⟨take, drop⟩ := checksum_split data data
    have big : ¬maxChunkLength < data.length := Nat.not_lt_of_ge sized
    simp [decodeChunk, uncompressedType, compressedType, take, drop, big, checksum_decodes]

theorem encoded_read (data block tail : List UInt8) (sized : data.length ≤ maxChunkLength)
    (compressed : block.length ≤ data.length)
    (header : ∃ remaining, readPreamble block = .ok (data.length, remaining))
    (reference : decompressList block = .ok data) :
    readChunk (encodedChunk data block ++ tail) = .ok (data, tail) := by
  apply readWrapped
  · have reduced : data.length ≤ 65536 := sized
    rw [List.length_append, checksum_length]
    omega
  · obtain ⟨remaining, validHeader⟩ := header
    obtain ⟨take, drop⟩ := checksum_split data block
    have big : ¬maxChunkLength < data.length := Nat.not_lt_of_ge sized
    simp [decodeChunk, drop, take, validHeader, reference, big, checksum_decodes]

theorem selected_read (data block tail : List UInt8) (sized : data.length ≤ maxChunkLength)
    (header : ∃ remaining, readPreamble block = .ok (data.length, remaining))
    (reference : decompressList block = .ok data) :
    readChunk (selectedChunk data block ++ tail) = .ok (data, tail) := by
  unfold selectedChunk
  split
  · rename_i smaller
    exact encoded_read data block tail sized (by omega) header reference
  · exact raw_read data tail sized

theorem selected_length (data block : List UInt8) :
    (selectedChunk data block).length ≤ data.length + 8 := by
  unfold selectedChunk
  split <;> simp only [rawChunk, encodedChunk, wrapChunk, List.length_cons, List.length_append,
    Vector.length_toList, checksum_length]
  · omega
  · omega

theorem stream_id_read (tail : List UInt8) : readChunk (streamIdentifier ++ tail) = .ok ([], tail) := by
  have asChunk : streamIdentifier = wrapChunk streamIdentifierType (streamIdentifier.drop 4) := by decide
  rw [show streamIdentifier ++ tail = wrapChunk streamIdentifierType (streamIdentifier.drop 4) ++ tail
    from congrArg (· ++ tail) asChunk]
  exact readWrapped _ _ _ _ (by decide) rfl

end Snappy.FrameCompress
