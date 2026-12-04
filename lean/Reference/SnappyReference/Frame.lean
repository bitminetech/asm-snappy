import SnappyReference.Block
import EthLib.Networking.Snappy.Frame

namespace SnappyReference

open EthLib.Networking.Snappy

def frameDataChunkCount (count : Nat) : Nat :=
  (count + maxChunkLength - 1) / maxChunkLength

def frameBound (count : Nat) : Nat :=
  streamIdentifier.length + count + 8 * frameDataChunkCount count

def frameCompressSize (count : Nat) : Except Refusal Nat :=
  let size := byteListHeaderSize + frameBound count
  if size < 2 ^ 64 then .ok size else .error .tooLarge

def crc32c (input : ByteArray) : Nat := (maskedCrc input).toNat

def frameEncoding (input stream : ByteArray) : Prop :=
  stream.size ≤ frameBound input.size ∧ decodeFrames stream = .ok input

/-- Translate EthLib frame errors to the native Snappy status classes. -/
def frameRefusal : FrameError → Refusal
  | .missingStreamIdentifier _ | .badStreamIdentifier _ => .streamIdentifier
  | .headerTruncated _ | .chunkPastEnd .. => .truncated
  | .checksumTruncated _ | .chunkTooLarge _ => .chunkLength
  | .checksumMismatch .. => .checksum
  | .block _ => .corrupt
  | .reservedUnskippable _ => .unskippableChunk

/-- The length check used before decoding or verifying a frame chunk. -/
def readDataLength (type : UInt8) (body : List UInt8) : Except Refusal Nat :=
  if type == compressedType || type == uncompressedType then
    if body.length < 4 then .error .chunkLength
    else if type == compressedType then
      ((readPreamble (body.drop 4)).map (·.1)).mapError fun _ => .corrupt
    else .ok (body.length - 4)
  else .ok 0

/-- Read an exact amount. Keep the ABI's refusal order and stop before the next chunk. -/
def readFrameChunks (need : Nat) (first : Bool) (bytes : List UInt8)
    (output : ByteArray) (consumed : Nat) : Nat → Except Refusal (ByteArray × Nat)
  | 0 => if need == 0 then .ok (output, consumed) else .error .truncated
  | fuel + 1 =>
    if need == 0 then .ok (output, consumed)
    else match bytes with
    | type :: l0 :: l1 :: l2 :: rest => do
      if first && type != streamIdentifierType then throw .streamIdentifier
      if type >= 2 && type < 0x80 then throw .unskippableChunk
      let size := EthLib.Base.ByteOrder.ofLE #v[l0, l1, l2]
      if rest.length < size then throw .truncated
      let body := rest.take size
      let length ← readDataLength type body
      if maxChunkLength < length then throw .chunkLength
      if need < length then throw .tooLong
      let chunk ← (decodeChunk type body).mapError frameRefusal
      readFrameChunks (need - length) false (rest.drop size)
        (output ++ ⟨chunk.toArray⟩) (consumed + 4 + size) fuel
    | _ => .error .truncated

def frameUncompress (framed : ByteArray) (length outputSize : Nat) :
    Except Refusal (ByteArray × Nat) :=
  if outputSize < byteListHeaderSize + length then .error .bufferTooSmall
  else readFrameChunks length true framed.toList ByteArray.empty 0 framed.size

end SnappyReference
