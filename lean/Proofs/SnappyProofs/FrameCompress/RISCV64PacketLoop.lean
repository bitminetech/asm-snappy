import SnappyProofs.FrameCompress.RISCV64PacketInput
import SnappyProofs.FrameCompress.RISCV64PacketBytes
import SnappyProofs.FrameCompress.RISCV64TraceLength
import SnappyProofs.FrameCompress.EthLibStream

noncomputable section

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event site separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion)
open Snappy.FrameCompress (EncodedChunks block_with_preamble)

def remainingCost (n : Nat) : Nat := n + 8 * SnappyReference.frameDataChunkCount n

theorem remainingCost_step (n : Nat) (positive : 0 < n) :
    remainingCost n = 8 + min n 65536 + remainingCost (n - min n 65536) := by
  change n + 8 * ((n + 65536 - 1) / 65536) =
    8 + min n 65536 + ((n - min n 65536) + 8 * (((n - min n 65536) + 65536 - 1) / 65536))
  by_cases small : n ≤ 65536
  · rw [Nat.min_eq_left small]
    omega
  · rw [Nat.min_eq_right (by omega : 65536 ≤ n)]
    omega

theorem copyMem_cells {first second : Memory} (dst a : Addr) (bytes : List UInt8)
    (same : first.cells a = second.cells a) :
    (copyMem first dst bytes).cells a = (copyMem second dst bytes).cells a := by
  induction bytes generalizing first second dst with
  | nil => exact same
  | cons b rest ih =>
    apply ih
    by_cases equal : a = dst
    · subst a
      simp [Arm64.Memory.write8, Arm64.Memory.rawPerm, same]
    · simp [Arm64.Memory.write8, equal, same]

theorem copyMem_outside (memory : Memory) (dst a : Addr) (bytes : List UInt8)
    (away : ∀ i < bytes.length, a ≠ dst + BitVec.ofNat 64 i) :
    (copyMem memory dst bytes).cells a = memory.cells a := by
  induction bytes generalizing memory dst with
  | nil => rfl
  | cons first rest ih =>
    have head : a ≠ dst := by simpa using away 0 (by simp)
    have tail (i : Nat) (inside : i < rest.length) : a ≠ dst + 1#64 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact away (1 + i) (by simp only [List.length_cons]; omega)
    exact (ih (memory.write8 dst first.toBitVec) (dst + 1#64) tail).trans
      (by simp [Arm64.Memory.write8, head])

private theorem packet_preserves_stack {s : Invocation} (entry : Entry rawImage s) (_space : ProducesOutput s.place)
    (cur : Cursor s) (saved : FrameSaved s cur.memory) {cursor : Nat} {bytes : List UInt8}
    (_minimum : 24 ≤ cursor) (room : cursor + bytes.length ≤ s.place.outputCapacity) :
    FrameSaved s (copyMem cur.memory (s.place.output.base + BitVec.ofNat 64 cursor) bytes) := by
  intro i reg
  rw [← saved i reg]
  apply read64_eq_of_cells
  intro j lane
  apply copyMem_outside
  intro k nth same
  have stk : s.place.fullStack.contains (s.place.stackAt (8 * i) + BitVec.ofNat 64 j) 1 := by
    rw [stackAt_add]
    exact stackWithin entry (by omega) (by decide)
  have target : s.place.output.contains (s.place.output.base + BitVec.ofNat 64 cursor + BitVec.ofNat 64 k) 1 := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact Snappy.ReadLength.RISCV64.containsOffset (entry.valid s.place.output (by simp))
      (by have cap := entry.outputGeometric.2; omega) (by decide)
  exact separatedPoint (outputStackSeparate entry) target (same ▸ stk)

def roundTrace (p : Placement) (position cursor width : Nat) (encoded : ByteArray)
    (crc raw : List Event) : List Event :=
  let kind := packetKind width encoded
  let bytes := packetPayload p position width encoded
  encodePrefixTrace p position ++ crc ++ linearTrace p.code 160 varintSetup ++
    scheduleVarint p 3 width (preambleAt p) ++ rawArgsTrace p ++ raw ++ payloadChoiceTrace p ++
    packetTrace p kind (packetSource p position kind) (p.output.base + BitVec.ofNat 64 cursor) bytes.length

structure PacketRound (s : Invocation) (before after : Cursor s) (position cursor width : Nat)
    (data packet : List UInt8) (trace : List Event) : Prop where
  pc : after.cpu.pc = s.place.code + 128#64
  registers : LoopRegisters s.place after.cpu (position + width) (cursor + packet.length)
  input : data = rawPayload s.place position width
  nonempty : 0 < width
  fits : position + width ≤ s.place.bytes.length
  chosenWidth : width = nextWidth s.place position
  encoding : ∃ block, Snappy.FrameCompress.BlockEncoding data block ∧ packet = Snappy.FrameCompress.selectedChunk data block
  size : packet.length ≤ 8 + width
  steps : trace.length ≤ roundBudget
  fixed : FixedRegs before.cpu after.cpu
  schedule : ∃ atChoice atEmit : Cursor s, ∃ encoded : ByteArray, ∃ crc raw : List Event,
    EncodedIteration s before atChoice position cursor width encoded crc raw ∧
    PacketInput s atEmit (packetKind width encoded) position cursor width
      (packetSource s.place position (packetKind width encoded))
      (Snappy.Crc32c.RISCV64.maskedOutput (chunkBytes s.place position width))
      (packetPayload s.place position width encoded) ∧
    trace = roundTrace s.place position cursor width encoded crc raw ∧
    packet = packetBytes (packetKind width encoded) data (packetPayload s.place position width encoded)
  saved : FrameSaved s before.memory → FrameSaved s after.memory
  output : ∀ a, s.place.output.contains a 1 → after.memory.cells a =
    (copyMem before.memory (s.place.output.base + BitVec.ofNat 64 cursor) packet).cells a

theorem frame_round {s : Invocation} (entry : Entry rawImage s) (cur : Cursor s) {position cursor : Nat}
    (pc : cur.cpu.pc = s.place.code + 128#64) (layout : LoopRegisters s.place cur.cpu position cursor)
    (more : position < s.place.bytes.length) (space : ProducesOutput s.place) (minimum : 24 ≤ cursor)
    (outputRoom : cursor + remainingCost (s.place.bytes.length - position) ≤ s.place.outputCapacity) :
    ∃ after : Cursor s, ∃ trace data packet,
      Path s.place.code trace cur.machine after.machine ∧
      PacketRound s cur after position cursor (nextWidth s.place position) data packet trace := by
  let width := nextWidth s.place position
  let data := rawPayload s.place position width
  have recurrence := remainingCost_step (s.place.bytes.length - position) (by omega)
  change remainingCost (s.place.bytes.length - position) = 8 + width +
    remainingCost (s.place.bytes.length - position - width) at recurrence
  have room : cursor + 8 + width ≤ s.place.outputCapacity := by omega
  obtain ⟨encodedAt, encoded, crcEvents, rawEvents, prefixPath, encode⟩ := encode_iteration entry cur pc layout more space
  obtain ⟨emitAt, choose, ready, chosenFixed, chosenMem⟩ := prepare_packet entry encode minimum room space
  let kind := packetKind width encoded
  let bytes := packetPayload s.place position width encoded
  let target := s.place.output.base + BitVec.ofNat 64 cursor
  have payloadBound : bytes.length ≤ width := packetPayload_bound encode.fits encoded
  let packet := packetBytes kind data bytes
  have packetLen : packet.length = 8 + bytes.length := packetBytes_length _ _ _
  obtain ⟨after, emit, outPC, outRegs, fixedEnd, outMemory⟩ := emit_packet entry kind ready
  have algorithm : after.memory = copyMem emitAt.memory target packet := by
    rw [outMemory]
    change packetMem emitAt.memory kind target (Snappy.Crc32c.RISCV64.maskedOutput data.toByteArray) bytes = _
    exact packetMem_reference _ _ _ _ _ (by have widthBound := encode.widthRange.2; omega)
  have block : Snappy.FrameCompress.BlockEncoding data (encodedPayload width encoded) := by
    obtain ⟨atCall, call, returned⟩ := encode.invoked
    have ref := returned.reference
    change SnappyReference.blockElementsEncoding data.toByteArray encoded at ref
    have cap : data.toByteArray.size = width := by
      rw [List.size_toByteArray]
      exact rawPayload_length encode.fits
    have model := block_with_preamble (by rw [cap]; exact encode.widthRange.2) ref
    rw [cap, EthLib.Base.toList_eq_data_toList, List.toList_data_toByteArray] at model
    exact model
  have cost :
      (roundTrace s.place position cursor width encoded crcEvents rawEvents).length ≤ roundBudget := by
    have a := width_cost s.place position
    have b := varint_cost s.place 3 width (preambleAt s.place)
    have c := packet_cost s.place kind bytes.length (packetSource s.place position kind) target
    have d := encode.crcCost
    have e := Nat.le_trans encode.encoderCost (encoder_bound_monotone encode.widthRange.2)
    have w := encode.widthRange.2
    change (packetTrace s.place kind (packetSource s.place position kind) target bytes.length).length ≤
      30 + 7 * bytes.length at c
    change crcEvents.length = 11 * width + 22 at d
    unfold roundTrace roundBudget encodePrefixTrace
    simp only [List.length_append, List.length_cons, linearTrace_length]
    have args : (crcCallTrace s.place).length = 6 := rfl
    have varint : varintSetup.length = 2 := rfl
    have rawArgs : (rawArgsTrace s.place).length = 5 := rfl
    have choice : (payloadChoiceTrace s.place).length = 6 := rfl
    change (widthTrace s.place position).length + 1 + (crcCallTrace s.place).length +
      crcEvents.length + varintSetup.length + (scheduleVarint s.place 3 width (preambleAt s.place)).length +
      (rawArgsTrace s.place).length + rawEvents.length + (payloadChoiceTrace s.place).length +
      (packetTrace s.place kind (packetSource s.place position kind) target bytes.length).length ≤ _
    omega
  refine ⟨after, roundTrace s.place position cursor width encoded crcEvents rawEvents, data, packet, ?_,

    ⟨outPC, ?_, rfl, encode.widthRange.1, encode.fits, rfl,
     ⟨encodedPayload width encoded, block, selected_packet encode.fits encoded⟩, by omega, cost, (encode.fixed.trans chosenFixed).trans fixedEnd,
     ⟨encodedAt, emitAt, encoded, crcEvents, rawEvents, encode, ready, rfl, rfl⟩, ?_, ?_⟩⟩
  · simpa only [roundTrace, List.append_assoc] using prefixPath.append (choose.append emit)
  · rw [packetLen, ← Nat.add_assoc]
    exact outRegs
  · intro saved
    rw [algorithm]
    apply packet_preserves_stack entry space emitAt (by rw [chosenMem]; exact encode.saved saved) minimum
    omega
  · intro a inOutput
    rw [algorithm, chosenMem]
    exact copyMem_cells target a packet (encode.output a inOutput)

end Snappy.FrameCompress.RISCV64
