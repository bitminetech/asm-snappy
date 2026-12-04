import SnappyProofs.FrameCompress.X86_64EncoderPair
import SnappyProofs.FrameCompress.X86_64Advance
import SnappyProofs.FrameCompress.X86_64ChecksumPhase
import SnappyProofs.FrameCompress.X86_64ChunkGate
import SnappyProofs.FrameCompress.X86_64PreambleEntry
import SnappyProofs.FrameCompress.X86_64Choose

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

def chosenAddress (p : Placement) (position : Nat) : CopyKind → Val
  | .compressed => preambleAt p
  | .uncompressed => p.source + BitVec.ofNat 64 position

def chosenHeaderTrace (p : Placement) (cursor : Nat) : CopyKind → List (List Access)
  | .compressed => compressed_header_trace p.code p.localBase (p.target + BitVec.ofNat 64 cursor)
  | .uncompressed => uncompressed_header_trace p.code p.localBase (p.target + BitVec.ofNat 64 cursor)

def chosenJoinTrace (p : Placement) : CopyKind → List (List Access)
  | .compressed => [[⟨.fetch, p.code + 342#64, 2⟩]]
  | .uncompressed => []

def roundPrefixTrace (s : Invocation) (position width : Nat) : List (List Access) :=
  chunkCheckTrace s.place.code ++ chunkLimitTrace s.place.code ++ checksumCallTrace s.place.code s.place.localBase ++
    (crcSchedule s.place position (chunkBytes s position width)).map checksumAccesses ++
    preambleEntryTrace s.place.code s.place.localBase ++
    varintTrace s.place.code (preambleAt s.place) width 3 ++
    encoderCallTrace s.place.code s.place.localBase

def roundSuffixTrace (s : Invocation) (position cursor : Nat) (kind : CopyKind) (length : Nat) : List (List Access) :=
  selectTrace s.place.code s.place.localBase ++ chosenHeaderTrace s.place cursor kind ++
    copyTrace s.place.code (chosenAddress s.place position kind) (s.place.target + BitVec.ofNat 64 cursor + 8#64)
      kind length ++
    chosenJoinTrace s.place kind ++ advanceTrace s.place.code s.place.localBase

structure RoundSchedule (s : Invocation) (position cursor width : Nat) (block : List UInt8)
    (trace : List Observation) : Prop where
  checksum : ChecksumEntry s position width
  packetFits :
    let source := (chunkBytes s position width).toList
    let kind := chooseKind source.length block.length
    cursor + 8 + (choosePayload kind source block).length ≤ s.place.outputCapacity
  encoded : ∃ (start finish : Cpu) (result : ByteArray) (raw : List Snappy.CompressBlock.X86_64.Access),
    let groups := (Snappy.FrameCompress.preamble width).length
    EncoderLayout s start position width groups ∧
    RawRuns (rawState s start start width groups) (rawState s start finish width groups) (rawGroups raw []).length raw ∧
    EncodedBlock s start finish position width groups result (rawGroups raw []) ∧
    (∀ i b, s.place.input.toList[i]? = some b → start.mem.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec) ∧
    block = Snappy.FrameCompress.preamble width ++ result.toList ∧
    let input := (chunkBytes s position width).toList
    let kind := chooseKind input.length block.length
    let payload := choosePayload kind input block
    trace.map Observation.accesses = roundPrefixTrace s position width ++
      (rawGroups raw []).map Observation.accesses ++ roundSuffixTrace s position cursor kind payload.length

theorem RoundSchedule.relative {s t : Invocation} {position cursor width : Nat} {a b : List UInt8}
    {left right : List Observation} (same : s.place = t.place) (e1 : Entry s) (e2 : Entry t)
    (rawRelative : EncoderRelative) (one : RoundSchedule s position cursor width a left)
    (two : RoundSchedule t position cursor width b right) :
    a = b ∧ left.map Observation.accesses = right.map Observation.accesses := by
  obtain ⟨start1, _, data1, raw1, lay1, acts1, done1, source1, shape1, trace1⟩ := one.encoded
  obtain ⟨start2, _, data2, raw2, lay2, acts2, done2, source2, shape2, trace2⟩ := two.encoded
  have related := lay1.relativeEntry same lay2 source1 source2
  obtain ⟨_, runs, relation⟩ := rawRelative (lay1.owns e1) (lay2.owns e2) related acts1 acts2
  have bytes1 := done1.encoding.1
  have bytes2 := done2.encoding.1
  rw [chunk_size lay1.inputBound] at bytes1
  rw [chunk_size lay2.inputBound] at bytes2
  have equal := encoder_outcome_bytes done1 done2 relation bytes1 bytes2 lay1.chunkBound
  have block : a = b := by rw [shape1, shape2, equal]
  refine ⟨block, ?_⟩
  rw [trace1, trace2, runs, block]
  simp [roundPrefixTrace, roundSuffixTrace, chunkBytes, same]

end Snappy.FrameCompress.X86_64
