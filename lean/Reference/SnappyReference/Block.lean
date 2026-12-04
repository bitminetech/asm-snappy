import EthLib.Networking.Snappy.Block

namespace SnappyReference

open EthLib.Networking.Snappy

inductive Refusal where
  | bufferTooSmall
  | corrupt
  | tooLarge
  | streamIdentifier
  | unskippableChunk
  | chunkLength
  | checksum
  | truncated
  | tooLong
  deriving DecidableEq, Repr

def Refusal.status : Refusal → Nat
  | .bufferTooSmall => 1
  | .corrupt => 2
  | .tooLarge => 3
  | .streamIdentifier => 4
  | .unskippableChunk => 5
  | .chunkLength => 6
  | .checksum => 7
  | .truncated => 8
  | .tooLong => 9

def byteListHeaderSize : Nat := 24

def blockBound (count : Nat) : Nat := 32 + count + count / 6

def compressSize (count : Nat) : Except Refusal Nat :=
  if maxUncompressedLength < count then .error .tooLarge
  else .ok (byteListHeaderSize + blockBound count)

def readLength (bytes : List UInt8) : Option (Nat × Nat) :=
  (readPreamble bytes).toOption.map fun (length, remaining) =>
    (length, bytes.length - remaining.length)

def getUncompressedLength (bytes : ByteArray) : Except Refusal Nat :=
  (declaredLength bytes).mapError fun _ => .corrupt

def uncompressBlock (bytes : List UInt8) (declared : Nat) : Except Refusal ByteArray := do
  let decoded ← (decompressElements declared bytes ByteArray.empty bytes.length).mapError
    fun _ => Refusal.corrupt
  if decoded.size == declared then .ok decoded else .error .corrupt

def uncompress (bytes : ByteArray) (outputSize : Nat) : Except Refusal ByteArray := do
  let (declared, payload) ← (readPreamble bytes.toList).mapError fun _ => Refusal.corrupt
  if outputSize < byteListHeaderSize + declared then .error .bufferTooSmall
  else uncompressBlock payload declared

/-- Snappy permits multiple block encodings of the same bytes. -/
def blockEncoding (input block : ByteArray) : Prop :=
  block.size ≤ blockBound input.size ∧ decompress block = .ok input

/-- The internal compressor emits elements without a preamble. -/
def blockElementsEncoding (input elements : ByteArray) : Prop :=
  elements.size ≤ blockBound input.size ∧
    uncompressBlock elements.toList input.size = .ok input

end SnappyReference
