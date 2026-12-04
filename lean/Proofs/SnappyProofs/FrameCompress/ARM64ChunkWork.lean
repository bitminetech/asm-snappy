import SnappyProofs.FrameCompress.ARM64EncodeChunk

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (StackReadable)

structure ChunkWork (s : Invocation) (cpu : State) (position width : Nat) : Prop where
  checksum : ChecksumEntry s cpu position width
  scratch : cpu.readReg64 .x21 = s.place.scratch.base
  block : cpu.readReg64 .x26 = s.place.scratch.base + BitVec.ofNat 64 blockOffset
  maximum : width ≤ 65536
  capacity : scratchBytes ≤ s.place.scratchCapacity

private theorem stackWordsApart (sp : Addr) (a b : Nat) (close : a + 8 ≤ b ∨ b + 8 ≤ a)
    (limitA : a < 128) (limitB : b < 128) :
    ∀ i < 8, ∀ j < 8, sp + BitVec.ofNat 64 a + BitVec.ofNat 64 i ≠
      sp + BitVec.ofNat 64 b + BitVec.ofNat 64 j := by
  intro i hi j hj same
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at same
  have word := (BitVec.add_right_inj sp).mp same
  have numbers := congrArg BitVec.toNat word
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at numbers
  omega

theorem ChecksumComplete.preamble_entry {s : Invocation} {cpu returned : State} {position width : Nat}
    (chunk : ChunkWork s cpu position width) (entry : Entry s)
    (checksum : ChecksumComplete s cpu returned position width) :
    PreambleEntry s returned position width := by
  have stack : StackReadable returned.mem returned.sp := by
    rw [checksum.checksum, checksum.stack]
    intro i within
    exact write64_keeps_readable _ _ _ _ _ (write64_keeps_readable _ _ _ _ _
      (write64_keeps_readable _ _ _ _ _ (chunk.checksum.stack i within)))
  have pointer : returned.mem.read64 (spanAt returned) = sourceOffset s.place position := by
    rw [checksum.checksum]
    simp only [spanAt, checksumAt, checksum.stack, BitVec.add_assoc cpu.sp 96#64 8#64,
      show 96#64 + 8#64 = 104#64 from rfl]
    rw [write64_read64_outside, write64_read64_outside, write64_read64_same]
    · exact stackWordsApart cpu.sp 96 104 (by decide) (by decide) (by decide)
    · exact stackWordsApart cpu.sp 96 112 (by decide) (by decide) (by decide)
  have length : returned.mem.read64 (spanAt returned + 8#64) = BitVec.ofNat 64 width := by
    rw [checksum.checksum]
    simp only [spanAt, checksumAt, checksum.stack, BitVec.add_assoc cpu.sp 96#64 8#64,
      show 96#64 + 8#64 = 104#64 from rfl]
    rw [write64_read64_outside, write64_read64_same]
    exact stackWordsApart cpu.sp 104 112 (by decide) (by decide) (by decide)
  exact ⟨checksum.pc, checksum.keep.wrapper_image entry, checksum.live, checksum.stack.trans chunk.checksum.saved,
    stack, pointer, length, checksum.count.trans chunk.checksum.count,
    (checksum.registers 21 (by decide) (by decide)).trans chunk.scratch,
    (checksum.registers 26 (by decide) (by decide)).trans chunk.block,
    chunk.maximum, chunk.checksum.fits, chunk.capacity, checksum.keep⟩

/-- A nonempty chunk is checksummed and encoded by the linked callees. Its
block bytes have a verified EthLib length preamble and raw-block encoding. -/
theorem replay_chunk_work {s : Invocation} {cpu : State} {position width : Nat}
    (entry : Entry s) (images : CalleeImages s.place s.cpu.mem) (chunk : ChunkWork s cpu position width) :
    ∃ (afterChecksum ready finish : State) (encoded : ByteArray) (crcTrace : List Snappy.Crc32c.ARM64.Event)
      (blockTrace : Nat × List Snappy.CompressBlock.ARM64.Access) (localSteps : Nat),
      Steps (program s.place.code) cpu afterChecksum ∧
      Steps (program s.place.code) afterChecksum ready ∧ Steps (program s.place.code) ready finish ∧
      localSteps ≤ 25 ∧
      ChecksumComplete s cpu afterChecksum position width ∧
      PreparedEncoder s afterChecksum ready position width ∧
      crcTrace.length = 8 * width + 14 ∧
      Snappy.CompressBlock.ARM64.CallResult (blockBase s.place.code) ready finish encoded blockTrace.1 blockTrace.2 ∧
      finish.pc = s.place.code + 252#64 ∧
      Snappy.FrameCompress.BlockEncoding (chunkBytes s.place.input position width).toList
        (Snappy.FrameCompress.preamble width ++ encoded.toList) := by
  obtain ⟨_, afterChecksum, _, crcTrace, setup, crc, called, checked, _, _⟩ :=
    checksum_chunk entry images chunk.checksum
  obtain ⟨ready, localSteps, _, preamble, bound, prepared⟩ :=
    prepare_chunk_encoder entry (checked.preamble_entry chunk entry)
  obtain ⟨finish, count, trace, encoded, retired, result, pc, encoding⟩ :=
    encode_chunk entry images prepared.grants
  have checksumCount := called.count
  rw [chunkBytes_size chunk.checksum.fits] at checksumCount
  exact ⟨afterChecksum, ready, finish, encoded, crcTrace, (count, trace), localSteps,
    Snappy.GetUncompressedLength.ARM64.append_steps setup.actual crc, preamble.actual, retired,
    bound, checked, prepared, checksumCount, result, pc, encoding⟩

end Snappy.FrameCompress.ARM64
