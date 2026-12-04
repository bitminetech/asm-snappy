import SnappyProofs.FrameCompress.RISCV64PacketGeometry

noncomputable section

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion)
open Snappy.FrameCompress (preamble preamble_size)

theorem encoded_snapshot {s : Invocation} {cur after : Cursor s} {position cursor width : Nat}
    {encoded : ByteArray} {crcTrace trace : List Event}
    (done : EncodedIteration s cur after position cursor width encoded crcTrace trace)
    {i : Nat} {b : UInt8} (found : (encodedPayload width encoded)[i]? = some b) :
    after.memory.read8 (preambleAt s.place + BitVec.ofNat 64 i) = b.toBitVec := by
  by_cases header : i < (preamble width).length
  · exact done.header i b (by
      rw [encodedPayload, List.getElem?_append_left header] at found
      exact found)
  · obtain ⟨atCall, ready, returned⟩ := done.invoked
    have element : encoded.toList[i - (preamble width).length]? = some b := by
      rw [encodedPayload, List.getElem?_append_right (by omega)] at found
      exact found
    have read := returned.written _ _ element
    change after.memory.read8 (preambleAt s.place + BitVec.ofNat 64 (preamble width).length +
      BitVec.ofNat 64 (i - (preamble width).length)) = _ at read
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show (preamble width).length + (i - (preamble width).length) = i by omega] at read
    exact read

private theorem raw_snapshot {s : Invocation} (entry : Entry rawImage s) (after : Cursor s)
    {position width i : Nat} {b : UInt8} (found : (rawPayload s.place position width)[i]? = some b) :
    after.memory.read8 (chunkAddress s.place position + BitVec.ofNat 64 i) = b.toBitVec := by
  have fits : i < width := by
    have index := (List.getElem?_eq_some_iff.mp found).1
    simp only [rawPayload, List.length_take] at index
    omega
  rw [rawPayload, List.getElem?_take_of_lt fits, List.getElem?_drop] at found
  rw [chunkAddress, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact inputByte entry after found

theorem prepare_packet {s : Invocation} (entry : Entry rawImage s) {before after : Cursor s} {position cursor width : Nat}
    {encoded : ByteArray} {crcTrace trace : List Event}
    (done : EncodedIteration s before after position cursor width encoded crcTrace trace)
    (headroom : 24 ≤ cursor) (room : cursor + 8 + width ≤ s.place.outputCapacity)
    (space : ProducesOutput s.place) :
    ∃ chosen : Cursor s, Path s.place.code (payloadChoiceTrace s.place) after.machine chosen.machine ∧
      PacketInput s chosen (packetKind width encoded) position cursor width
        (packetSource s.place position (packetKind width encoded))
        (Snappy.Crc32c.RISCV64.maskedOutput (chunkBytes s.place position width)) (packetPayload s.place position width encoded) ∧
      FixedRegs after.cpu chosen.cpu ∧ chosen.memory = after.memory := by
  obtain ⟨raw, ready, returned⟩ := done.invoked
  have written : after.memory.read64 (s.place.stackAt 104) =
      after.cpu.reg 24 + BitVec.ofNat 64 (encodedPayload width encoded).length := by
    have word := returned.cursor
    change after.memory.read64 (s.place.stackAt 104) =
      preambleAt s.place + BitVec.ofNat 64 (preamble width).length + BitVec.ofNat 64 encoded.size at word
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, ← encodedPayload_length] at word
    rw [done.layout.compressed]
    exact word
  have size : (encodedPayload width encoded).length < 2 ^ 64 := by
    rw [encodedPayload_length]
    have bounded := returned.bound
    rw [raw_input_length ready] at bounded
    have h := done.widthRange.2
    have pad := preamble_size width h
    omega
  obtain ⟨chosen, decision, selected⟩ := choose_packet entry after done.pc done.layout.general.stack written
     done.widthReg done.sum size done.widthRange.2
  have stable (r : Reg) (r7 : r ≠ 7#5 := by decide) (r28 : r ≠ 28#5 := by decide)
      (r29 : r ≠ 29#5 := by decide) := selected.registers r r7 r28 r29
  have layout : LoopRegisters s.place chosen.cpu position cursor :=
    ⟨⟨(stable 2).trans done.layout.general.stack, (stable 9).trans done.layout.general.payload,
      (stable 18).trans done.layout.general.count, (stable 19).trans done.layout.general.scratch,
      (stable 20).trans done.layout.general.output⟩, (stable 21).trans done.layout.position,
      (stable 22).trans done.layout.cursor, (stable 24).trans done.layout.compressed⟩
  have widthWord := (stable 23).trans done.widthReg
  let payload := packetPayload s.place position width encoded
  have len : payload.length ≤ width := packetPayload_bound done.fits encoded
  have enough : cursor + 8 + payload.length ≤ s.place.outputCapacity := by
    omega
  have outputLane (i : Nat) (within : i < 8 + payload.length) :=
    packet_destination entry space headroom enough within
  have fallbackSize := rawPayload_length done.fits
  have rawReadable {i : Nat} (small : i < width) := loadPayload entry done.fits small
  have bound := done.widthRange.2
  have inputPos : 0 < s.place.bytes.length := by have := done.fits; have := done.widthRange.1; omega
  have encodedReadable {i : Nat} (small : i < 65536) := packet_scratch_byte entry space small
  refine ⟨chosen, decision, ⟨?_, layout, selected.checksum, widthWord, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun r stay => stable r (stay.ne (by decide)) (stay.ne (by decide)) (stay.ne (by decide)), selected.memory⟩
  · unfold packetKind
    rw [selected.pc]
    split <;> rfl
  · by_cases fallback : chooseUncompressed (encodedPayload width encoded).length width
    · simp only [packetKind, packetPayload, ite_eq_left fallback, CopyKind.countReg, fallbackSize]
      exact widthWord
    · simp only [packetKind, packetPayload, ite_eq_right fallback, CopyKind.countReg]
      exact selected.encodedCount
  · by_cases fallback : chooseUncompressed (encodedPayload width encoded).length width
    · simp only [packetKind, packetSource, ite_eq_left fallback, CopyKind.sourceReg]
      rw [layout.general.payload, layout.position]
      rfl
    · simp only [packetKind, packetSource, ite_eq_right fallback, CopyKind.sourceReg]
      exact layout.compressed
  · change payload.length < 2 ^ 64
    omega
  · intro i within
    have small : i < width := by
      change i < payload.length at within
      omega
    by_cases fallback : chooseUncompressed (encodedPayload width encoded).length width
    · simp only [packetKind, packetSource, ite_eq_left fallback]
      exact .inl (.inr (.inl (rawReadable small)))
    · simp only [packetKind, packetSource, ite_eq_right fallback]
      exact .inr (.inr ⟨space, encodedReadable (by omega)⟩)
  · intro i within
    exact .inr (.inr (.inl ⟨space, outputLane i within⟩))
  · intro i atSource j target same
    have small : i < width := by
      change i < payload.length at atSource
      omega
    have dest := containsSubregion (outputPayloadIn entry space) (outputLane j target)
    by_cases fallback : chooseUncompressed (encodedPayload width encoded).length width
    · simp only [packetKind, packetSource, ite_eq_left fallback] at same
      have src := containsSubregion (inputPayloadIn entry inputPos) (rawReadable small)
      exact separatedPoint (inputOutputSeparate entry) src (same.symm ▸ dest)
    · simp only [packetKind, packetSource, ite_eq_right fallback] at same
      have src := containsSubregion (scratchDataIn entry space) (encodedReadable (i := i) (by omega))
      exact separatedPoint (scratchOutputSeparate entry) src (same.symm ▸ dest)
  · intro i b found
    rw [selected.memory]
    by_cases fallback : chooseUncompressed (encodedPayload width encoded).length width
    · simp only [packetPayload, packetKind, packetSource, ite_eq_left fallback] at found ⊢
      exact raw_snapshot entry after found
    · simp only [packetPayload, packetKind, packetSource, ite_eq_right fallback] at found ⊢
      exact encoded_snapshot done found

end Snappy.FrameCompress.RISCV64
