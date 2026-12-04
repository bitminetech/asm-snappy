import SnappyProofs.FrameUncompress.X86_64CompressedReference
import SnappyProofs.FrameUncompress.X86_64CompressedWritten

namespace Snappy.FrameUncompress.X86_64

open X86 SnappyReference
open Snappy.ReadLength.X86_64 (Access Region)
open Snappy.UncompressBlock.X86_64 (outputBase outputSize outputHeader OutputHeaderByte sourceBytes)

/-- A successful compressed body initializes the complete decoded payload,
including bytes whose values agree with their prior contents. -/
theorem compressedOutputWritten {start : Invocation} (entry : Entry start)
    {used produced need : Nat} {encoded : List UInt8} {trace : List (List Access)} {bytes : ByteArray}
    (scheduled : CompressedSchedule start used produced need encoded trace)
    (decoded : compressedPayload need encoded = .ok bytes) (i : Nat) (inside : i < bytes.size) :
    Written trace (compressedDestination start.place produced + BitVec.ofNat 64 i) := by
  obtain ⟨n, taken, read, bounded, reference⟩ := acceptsCompressedPayload decoded
  simp only [CompressedSchedule, read, ite_eq_right bounded] at scheduled
  obtain ⟨decodedTrace, ⟨cpu, ret, _, core, ready, elements, ran, exactDecoder⟩, exactAll⟩ := scheduled
  have success : Snappy.UncompressBlock.X86_64.reference (Decoder.decoderState start cpu).cpu = .ok bytes := by
    change uncompressBlock (sourceBytes cpu) (outputSize cpu) = _
    rw [elements, ready.outputCount]
    exact reference
  have written := CompressedBlockTrace.successfulWrites (Decoder.typedEntry entry ready) ran.1 success i inside
  change Written _ (outputBase cpu + BitVec.ofNat 64 i) at written
  rw [ready.outputAddress] at written
  rw [exactAll, exactDecoder]
  exact written.before.after.after.after.after

/-- At the CRC continuation, the block call's 16-byte output Span
descriptor has already been initialized by the enclosing machine rows. -/
theorem compressedChecksumDescriptorWritten {start : Invocation} (entry : Entry start)
    {used produced need : Nat} {encoded : List UInt8} {trace : List (List Access)} {bytes : ByteArray}
    (scheduled : CompressedSchedule start used produced need encoded trace)
    (decoded : compressedPayload need encoded = .ok bytes) {a : Val}
    (inDescriptor : (localSlot start.place 24 16).contains a 1) : Written trace a := by
  obtain ⟨n, taken, read, bounded, _⟩ := acceptsCompressedPayload decoded
  simp only [CompressedSchedule, read, ite_eq_right bounded] at scheduled
  obtain ⟨decodedTrace, ⟨cpu, _, _, core, ready, _, _, exactDecoder⟩, exactAll⟩ := scheduled
  have header : OutputHeaderByte cpu a := by
    unfold OutputHeaderByte outputHeader
    rw [ready.outputDescriptor]
    exact accessByteOfContains (kind := .read) inDescriptor
  have source (b : Val) (inside : (localSlot start.place 8 16).contains b 1) :
      Written ((compressedReaderEvents start.place used encoded ++ compressedLimitEvents start.place n) ++
        blockAdjustEvents start.place) b :=
    (compressedReaderHeaderWritten entry inside).before.before
  have written := CompressedBlockTrace.decoderArgumentsWritten entry ready source (.inr (.inl header))
  rw [exactAll, exactDecoder]
  simpa only [List.append_assoc] using
    (written.before (later := core.map (List.map blockAccess) ++ Decoder.returnEvents start.place))

end Snappy.FrameUncompress.X86_64
