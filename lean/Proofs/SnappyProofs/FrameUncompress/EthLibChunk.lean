import SnappyProofs.FrameUncompress.EthLibFrame

namespace Snappy.FrameUncompress

open EthLib.Networking.Snappy SnappyReference

@[local simp] private theorem throwRefusal {α : Type} (why : Refusal) :
    (throwThe Refusal why : Except Refusal α) = .error why := rfl

@[local simp] private theorem throwRefusalDirect {α : Type} (why : Refusal) :
    (throw why : Except Refusal α) = .error why := rfl

structure Chunk where
  length : Nat
  decoded : List UInt8
  consumed : Nat
  tail : List UInt8

/-- One iteration of the exact-length decoder before its recursive call. -/
def nextChunk (need : Nat) (first : Bool) : List UInt8 → Except Refusal Chunk
  | type :: low :: middle :: high :: rest => do
    if first && type != streamIdentifierType then throw .streamIdentifier
    if type >= 2 && type < 0x80 then throw .unskippableChunk
    let size := EthLib.Base.ByteOrder.ofLE #v[low, middle, high]
    if rest.length < size then throw .truncated
    let body := rest.take size
    let length ← readDataLength type body
    if maxChunkLength < length then throw .chunkLength
    if need < length then throw .tooLong
    let decoded ← (decodeChunk type body).mapError frameRefusal
    return ⟨length, decoded, 4 + size, rest.drop size⟩
  | _ => .error .truncated

theorem chunksStep (need : Nat) (first : Bool) (bytes : List UInt8) (output : ByteArray)
    (consumed fuel : Nat) :
    readFrameChunks need first bytes output consumed (fuel + 1) =
      if need = 0 then .ok (output, consumed)
      else (nextChunk need first bytes).bind (fun chunk =>
        readFrameChunks (need - chunk.length) false chunk.tail (output ++ ⟨chunk.decoded.toArray⟩)
          (consumed + chunk.consumed) fuel) := by
  by_cases noNeed : need = 0
  · subst need
    rfl
  · cases bytes with
    | nil => simp [readFrameChunks, noNeed, nextChunk, Except.bind]
    | cons type bytes =>
      cases bytes with
      | nil => simp [readFrameChunks, noNeed, nextChunk, Except.bind]
      | cons low bytes =>
        cases bytes with
        | nil => simp [readFrameChunks, noNeed, nextChunk, Except.bind]
        | cons middle bytes =>
          cases bytes with
          | nil => simp [readFrameChunks, noNeed, nextChunk, Except.bind]
          | cons high rest =>
            let size := EthLib.Base.ByteOrder.ofLE #v[low, middle, high]
            let body := rest.take size
            by_cases id : (first && type != streamIdentifierType) = true
            · simp [readFrameChunks, noNeed, nextChunk, id, bind, Except.bind]
            by_cases reserved : (type >= (2 : UInt8) && type < (0x80 : UInt8)) = true
            · simp [readFrameChunks, noNeed, nextChunk, id, reserved, bind, Except.bind]
            by_cases short : rest.length < size
            · simp [readFrameChunks, noNeed, nextChunk, id, reserved, short, size, bind, Except.bind]
            cases length : readDataLength type body with
            | error cause =>
              simp [readFrameChunks, noNeed, nextChunk, id, reserved, short, size, body, length, bind, Except.bind]
            | ok n =>
              by_cases large : maxChunkLength < n
              · simp [readFrameChunks, noNeed, nextChunk, id, reserved, short, size, body, length, large, bind,
                  Except.bind]
              by_cases long : need < n
              · simp [readFrameChunks, noNeed, nextChunk, id, reserved, short, size, body, length, large, long, bind,
                  Except.bind]
              cases read : (decodeChunk type body).mapError frameRefusal with
              | error cause =>
                simp [readFrameChunks, noNeed, nextChunk, id, reserved, short, size, body, length, large, long, read,
                  bind, Except.bind]
              | ok data =>
                simp [readFrameChunks, noNeed, nextChunk, id, reserved, short, size, body, length, large, long, read,
                  bind, Except.bind, pure, Except.pure, Nat.add_assoc]

theorem chunkShrinks {need : Nat} {first : Bool} {bytes : List UInt8} {chunk : Chunk}
    (parsed : nextChunk need first bytes = .ok chunk) :
    4 ≤ chunk.consumed ∧ chunk.consumed + chunk.tail.length = bytes.length ∧ chunk.length ≤ need := by
  cases bytes with
  | nil => contradiction
  | cons type bytes =>
    cases bytes with
    | nil => contradiction
    | cons low bytes =>
      cases bytes with
      | nil => contradiction
      | cons middle bytes =>
        cases bytes with
        | nil => contradiction
        | cons high rest =>
          let size := EthLib.Base.ByteOrder.ofLE #v[low, middle, high]
          let body := rest.take size
          by_cases noIdentifier : (first && type != streamIdentifierType) = true
          · simp [nextChunk, noIdentifier, bind, Except.bind] at parsed
          by_cases reserved : (type >= (2 : UInt8) && type < (0x80 : UInt8)) = true
          · simp [nextChunk, noIdentifier, reserved, bind, Except.bind] at parsed
          by_cases pastEnd : rest.length < size
          · simp [nextChunk, noIdentifier, reserved, pastEnd, size, bind, Except.bind] at parsed
          cases length : readDataLength type body with
          | error reason =>
            simp [nextChunk, noIdentifier, reserved, pastEnd, length, size, body, bind, Except.bind] at parsed
          | ok n =>
            by_cases tooLarge : maxChunkLength < n
            · simp [nextChunk, noIdentifier, reserved, pastEnd, length, tooLarge, size, body, bind, Except.bind,
                throw] at parsed
            by_cases tooLong : need < n
            · simp [nextChunk, noIdentifier, reserved, pastEnd, length, tooLarge, tooLong, size, body, bind,
                Except.bind] at parsed
            cases data : (decodeChunk type body).mapError frameRefusal with
            | error reason =>
              simp [nextChunk, noIdentifier, reserved, pastEnd, length, tooLarge, tooLong, size, body, data,
                bind, Except.bind] at parsed
            | ok decoded =>
              simp [nextChunk, noIdentifier, reserved, pastEnd, length, tooLarge, tooLong, size, body, data,
                bind, Except.bind, pure, Except.pure] at parsed
              subst chunk
              simp only [List.length_drop, List.length_cons]
              omega

end Snappy.FrameUncompress
