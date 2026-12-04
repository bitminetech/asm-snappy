import SnappyProofs.FrameCompress.ARM64PublicBlock
import SnappyProofs.FrameCompress.ARM64Machine

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.UncompressBlock.ARM64 (Access)
open Snappy.GetUncompressedLength.ARM64 (StackReadable StackSaved)

/-- Uniform linked instruction budget for a single frame chunk. -/
def iterationBound : Nat :=
  128 + 14 * 65536 + Snappy.CompressBlock.ARM64.retirementBound 65536

theorem emitted_for_choice (data block : List UInt8) (raw : Bool)
    (choice : raw = decide (¬block.length < data.length - data.length / 8)) :
    emittedBytes raw data (if raw then data else block) = Snappy.FrameCompress.selectedChunk data block := by
  by_cases smaller : block.length < data.length - data.length / 8
  · have selected : raw = false := by simp [choice, smaller]
    simp [selected, emittedBytes_eq, Snappy.FrameCompress.selectedChunk, smaller, Snappy.FrameCompress.encodedChunk]
  · have selected : raw = true := by simp [choice, smaller]
    simp [selected, emittedBytes_eq, Snappy.FrameCompress.selectedChunk, smaller, Snappy.FrameCompress.rawChunk]

structure IterationResult (s : Invocation) (before after : State) (position dst : Nat) (block : List UInt8) : Prop where
  next : LoopReady s after (position + nextWidth s position)
    (dst + (Snappy.FrameCompress.selectedChunk (chunkBytes s.place.input position (nextWidth s position)).toList block).length)
  encoding : Snappy.FrameCompress.BlockEncoding (chunkBytes s.place.input position (nextWidth s position)).toList block
  bytes : ∀ i, (fits : i <
      (Snappy.FrameCompress.selectedChunk (chunkBytes s.place.input position (nextWidth s position)).toList block).length) →
    after.mem.read8 (targetOffset s.place (dst + i)) =
      ((Snappy.FrameCompress.selectedChunk (chunkBytes s.place.input position (nextWidth s position)).toList block)[i]'fits).toBitVec
  unaffected : ∀ i < s.place.target.size,
    (i < dst ∨ dst + (Snappy.FrameCompress.selectedChunk (chunkBytes s.place.input position (nextWidth s position)).toList block).length ≤ i) →
    after.mem.cells (targetOffset s.place i) = before.mem.cells (targetOffset s.place i)

def Schedule.iteration (s : Invocation) (position dst : Nat) (block : List UInt8)
    (encoderEvents : List Snappy.CompressBlock.ARM64.Access) : List Access :=
  let width := nextWidth s position
  let raw := decide (¬block.length < width - width / 8)
  let frame := stackFloor s.cpu
  chunkGate s.place.code false ++ checksumCall s.place.code frame ++
    Checksum.trace (checksum s position width) ++
    encoder s.place.code frame (s.place.scratch.base + BitVec.ofNat 64 blockOffset) width ++
    Encoder.trace encoderEvents ++ representation s.place.code frame ++
    (emit s raw (if raw then position else blockOffset) dst (if raw then width else block.length) ++
      control s.place.code [416, 420])

def IterationObservation (s : Invocation) (position dst : Nat) (block : List UInt8) (trace : List Access) : Prop :=
  ∃ ready returned encoded steps encoderEvents,
    ChunkEncoderReady s ready position (nextWidth s position) (Snappy.FrameCompress.preamble (nextWidth s position)).length ∧
    Snappy.CompressBlock.ARM64.CallResult (blockBase s.place.code) ready returned encoded steps encoderEvents ∧
    block = Snappy.FrameCompress.preamble (nextWidth s position) ++ encoded.toList ∧
    trace = Schedule.iteration s position dst block encoderEvents

private theorem offsetDifferent {s : Invocation} (entry : Entry s) {i j : Nat}
    (left : i < s.place.target.size) (right : j < s.place.target.size) (different : i ≠ j) :
    targetOffset s.place i ≠ targetOffset s.place j := by
  intro same
  have mapped := entry.mapped s.place.target (by simp)
  unfold SupportedExtent at mapped
  have word : BitVec.ofNat 64 i = BitVec.ofNat 64 j := (BitVec.add_right_inj s.place.target.base).mp same
  have natural := congrArg BitVec.toNat word
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at natural
  exact different natural

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem replay_iteration_observed {s : Invocation} {cpu : State} {position dst : Nat}
    (entry : Entry s) (images : CalleeImages s.place s.cpu.mem)
    (loop : LoopReady s cpu position dst) (more : position < s.place.input.size) :
    ∃ finish steps trace block, MachinePath s.place.code steps trace cpu finish ∧ steps ≤ iterationBound ∧
      IterationResult s cpu finish position dst block ∧ IterationObservation s position dst block trace := by
  let width := nextWidth s position
  let bytes := chunkBytes s.place.input position width
  have ⟨positive, maximum, within⟩ := next_chunk more
  have dataSize : bytes.toList.length = width := by
    rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
    exact chunkBytes_size within
  obtain ⟨body, entered, info, startOut, startMem, coreRegs⟩ := loop.case_more_observed entry more
  obtain ⟨crcEntry, checked, crcEvents, setupCRC, _, crc, checksum, pcCRC, crcReady, crcTrace⟩ :=
    checksum_chunk_observed entry images info.checksum
  obtain ⟨blockInput, preTicks, setupBlock, preLength, prepared⟩ :=
    prepare_chunk_encoder_observed entry (checksum.preamble_entry info entry)
  obtain ⟨encodedState, blockTicks, _, encoded, _, result, encodedPC, blockEncoding⟩ := encode_chunk entry images prepared.grants
  obtain ⟨selector, raw, selection, selected⟩ :=
    replay_select_observed entry images info checksum prepared result encodedPC startOut (loop.chunk_room more)
  let payload := if raw then bytes.toList else Snappy.FrameCompress.preamble width ++ encoded.toList
  let block := Snappy.FrameCompress.preamble width ++ encoded.toList
  let frame := Snappy.FrameCompress.selectedChunk bytes.toList block
  have eqChoice : raw = decide (¬block.length < bytes.toList.length - bytes.toList.length / 8) := by
    rw [dataSize]
    exact selected.rawEq
  have asBytes : emittedBytes raw bytes.toList payload = frame := emitted_for_choice _ _ _ eqChoice
  have footprint : frame.length = 8 + payload.length := by
    rw [← asBytes]
    simp only [emittedBytes, List.length_append, chunkHeader_length, Snappy.FrameCompress.checksum_length]
  have volume : payload.length ≤ width := by
    have h := Snappy.FrameCompress.selected_length bytes.toList block
    change frame.length ≤ bytes.toList.length + 8 at h
    rw [dataSize] at h
    omega
  have outputExtent : dst + 8 + payload.length ≤ s.place.outputCapacity := selected.grants.targetFits
  have dataArray : (⟨bytes.toList.toArray⟩ : ByteArray) = bytes := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [EthLib.Base.toList_eq_data_toList]
  have crcWord : (selector.readReg64 .x11).setWidth 32 =
      (EthLib.Networking.Snappy.maskedCrc ⟨bytes.toList.toArray⟩).toBitVec := by
    rw [dataArray]
    exact selected.checksum
  obtain ⟨emitted, emitTicks, output, writes, complete⟩ :=
    replay_emit_chunk_observed entry selected.grants crcWord (by
      change payload.length + 4 < 2 ^ 64
      have cap : width ≤ 65536 := maximum
      omega)
  obtain ⟨finish, advanced, pc, positionNext, memory, stack, live, keep⟩ :=
    replay_chunk_advance_observed complete.image (complete.status.trans selected.grants.running) complete.pc
  have effects := after_block_effects entry prepared.grants result
  have dataUnchanged := before_emit_unchanged entry info checksum prepared result
  have stableCount : blockTicks ≤ Snappy.CompressBlock.ARM64.retirementBound width := by
    simpa only [prepared.grants.count] using result.bound
  have chunkSize : bytes.size = width := chunkBytes_size within
  have crcCount : crcEvents.length = 8 * width + 14 := by
    rw [← chunkSize]
    exact crc.count
  have iterations : Snappy.CompressBlock.ARM64.retirementBound width ≤
      Snappy.CompressBlock.ARM64.retirementBound 65536 := by
    unfold Snappy.CompressBlock.ARM64.retirementBound
    have widthBound : width ≤ 65536 := maximum
    have product := Nat.mul_le_mul (show 76 + 31 * width ≤ 76 + 31 * 65536 by omega) widthBound
    omega
  let path := ((((((MachinePath.wrapper entered).append (MachinePath.wrapper setupCRC)).append
    (MachinePath.checksum pcCRC crcReady crc)).append (MachinePath.wrapper setupBlock)).append
    (MachinePath.block result)).append (MachinePath.wrapper selection)).append
    ((MachinePath.wrapper output).append (MachinePath.wrapper advanced))
  have blockFrame : encodedState.sp = stackFloor s.cpu :=
    (congrArg State.sp result.runs.abi.stable).trans prepared.grants.current
  have afterFrame : finish.sp = stackFloor s.cpu :=
    stack.trans (complete.sp.trans (selected.sp.trans blockFrame))
  have permissions : ∀ a, finish.mem.perm a = s.cpu.mem.perm a := by
    intro a
    rw [memory, complete.permissions]
    exact selected.keep.permissions a
  have reg (i : BitVec 5) (hi : 19 ≤ i.toNat) (outside : i ≠ 23#5) (output : i ≠ 24#5) (sizeReg : i ≠ 25#5) (link : i ≠ 30#5) :
      finish.readReg64 (.gpr i) = cpu.readReg64 (.gpr i) := by
    rw [keep i outside, complete.registers i (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega) output,
      selected.registers i (by bv_omega) (by bv_omega) (by bv_omega)]
    have unchanged := result.runs.abi.registers i (by
      change decide (i.toNat < 18 ∧ i ≠ 1 ∧ i ≠ 2) = false
      simp [show ¬i.toNat < 18 by omega])
    have leaf : encodedState.readReg64 (.gpr i) = blockInput.readReg64 (.gpr i) := by
      simp [State.readReg64, RegFile.read, unchanged]
    exact leaf.trans ((prepared.registers i hi link).trans
      ((checksum.registers i hi link).trans (coreRegs i (by bv_omega) sizeReg)))
  have workReg (i : BitVec 5) (hi : 19 ≤ i.toNat) (output : i ≠ 24#5) (link : i ≠ 30#5) :
      emitted.readReg64 (.gpr i) = body.readReg64 (.gpr i) := by
    rw [complete.registers i (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega) output,
      selected.registers i (by bv_omega) (by bv_omega) (by bv_omega)]
    have unchanged := result.runs.abi.registers i (by
      change decide (i.toNat < 18 ∧ i ≠ 1 ∧ i ≠ 2) = false
      simp [show ¬i.toNat < 18 by omega])
    have leaf : encodedState.readReg64 (.gpr i) = blockInput.readReg64 (.gpr i) := by
      simp [State.readReg64, RegFile.read, unchanged]
    exact leaf.trans ((prepared.registers i hi link).trans (checksum.registers i hi link))
  have ptr : finish.readReg64 .x23 = BitVec.ofNat 64 (position + width) := by
    have atPos : emitted.readReg64 .x23 = body.readReg64 .x23 := workReg 23 (by decide) (by decide) (by decide)
    have atCount : emitted.readReg64 .x25 = body.readReg64 .x25 := workReg 25 (by decide) (by decide) (by decide)
    rw [positionNext, atPos, atCount, info.checksum.cursor, info.checksum.count, BitVec.ofNat_add]
  have finalOut : finish.readReg64 .x24 = targetOffset s.place (dst + frame.length) := by
    have value : finish.readReg64 .x24 = emitted.readReg64 .x24 := keep 24 (by decide)
    rw [value, complete.output, footprint, Nat.add_assoc]
  have targetCapacity := entry.capacityFits
  have lasting : ∀ a, (∀ i < frame.length, a ≠ targetOffset s.place (dst + i)) →
      finish.mem.cells a = selector.mem.cells a := by
    intro a different
    rw [memory]
    apply complete.outside
    intro i hi
    exact different i (by rw [footprint]; exact hi)
  have retained : Protected s finish.mem := by
    refine ⟨permissions, ?_⟩
    intro r member i inside
    have cells := lasting (r.base + BitVec.ofNat 64 i) (by
      intro j within
      rw [footprint] at within
      exact Ne.symm (Snappy.GetUncompressedLength.ARM64.disjointOffsets
        (entry.region_valid s.place.target (by simp)) (entry.region_valid r (List.mem_append_left _ member))
        (entry.targetSeparate r member) (i := dst + j) (by omega) inside))
    exact cells.trans (selected.keep.bytes r member i inside)
  have stackCells (i : Nat) (bound : i < 128) :
      finish.mem.cells (stackFloor s.cpu + BitVec.ofNat 64 i) =
        encodedState.mem.cells (stackFloor s.cpu + BitVec.ofNat 64 i) := by
    have h := lasting (stackFloor s.cpu + BitVec.ofNat 64 i) (by
      intro j within
      rw [footprint] at within
      exact entry.frame_output (localOffset := i) (offset := dst + j) bound (by omega))
    rw [selected.mem] at h
    exact h
  have readStack : StackReadable finish.mem finish.sp := by
    intro i within
    rw [afterFrame]
    have readable : encodedState.mem.canRead (stackFloor s.cpu + BitVec.ofNat 64 i) 8 = true := by
      rw [← prepared.grants.current]
      exact encoder_readable result.runs _ _ (prepared.grants.stack i within)
    apply readable_of_window (fun a => (permissions a).trans (effects.keep.permissions a).symm) _ readable
    intro j lane
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stackCells (i + j) (by omega)
  have saved : StackSaved s.cpu finish.mem := by
    intro i
    have loc : i.val < 12 := i.isLt
    refine (read64_eq_of_cells _ _ _ ?_).trans (loop.saved i)
    intro j lane
    change finish.mem.cells (stackFloor s.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j) =
      cpu.mem.cells (stackFloor s.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [stackCells _ (by omega), dataUnchanged.2 _ (by omega), startMem]
  have remaining : dst + frame.length + SnappyReference.frameBound (s.place.input.size - (position + width)) ≤
      s.place.outputCapacity + 10 := by
    have budget := loop.room
    have split := frame_bound_step (by omega : 0 < s.place.input.size - position)
    have index : s.place.input.size - position - width = s.place.input.size - (position + width) := by omega
    change SnappyReference.frameBound (s.place.input.size - position) =
      SnappyReference.frameBound (s.place.input.size - position - width) + width + 8 at split
    rw [split, index] at budget
    omega
  refine ⟨finish, _, _, block, path, ?_, ⟨?_, blockEncoding, ?_, ?_⟩, ?_⟩
  · change 6 + 5 + crcEvents.length + preTicks + blockTicks + 6 + (emitTicks + 2) ≤ iterationBound
    have writtenBound : emitTicks ≤ 6 * payload.length + 11 := writes
    have maxWidth : width ≤ 65536 := maximum
    unfold iterationBound
    omega
  · exact ⟨pc, live.trans (complete.status.trans selected.grants.running), afterFrame,
      (reg 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.source,
      (congrArg BitVec.toNat (reg 20 (by decide) (by decide) (by decide) (by decide) (by decide))).trans loop.total,
      (reg 21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.scratch,
      (reg 22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.target,
      ptr, finalOut, (reg 26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.work,
      readStack, saved, retained, loop.owned, within, remaining⟩
  · intro i fits
    rw [memory]
    have valid : i < (emittedBytes raw bytes.toList payload).length := by rw [asBytes]; exact fits
    have value : emitted.mem.read8 (targetOffset s.place (dst + i)) =
        ((emittedBytes raw bytes.toList payload)[i]'valid).toBitVec := complete.bytes i valid
    have read := congrArg (fun rows : List UInt8 => rows[i]?) asBytes
    have dstFits : i < frame.length := fits
    change (emittedBytes raw bytes.toList payload)[i]? = frame[i]? at read
    rw [List.getElem?_eq_getElem valid, List.getElem?_eq_getElem dstFits] at read
    exact value.trans (congrArg UInt8.toBitVec (Option.some.inj read))
  · intro i room outside
    change i < dst ∨ dst + frame.length ≤ i at outside
    have blank := lasting (targetOffset s.place i) (by
      intro j inChunk
      have room' : dst + j < s.place.target.size := by rw [footprint] at inChunk; omega
      exact offsetDifferent entry room room' (by omega))
    rw [blank, selected.mem, dataUnchanged.1 i room, startMem]
  · refine ⟨blockInput, encodedState, encoded, blockTicks, _, prepared.grants, result, rfl, ?_⟩
    simp only [Schedule.iteration]
    rw [← show raw = decide (¬block.length < width - width / 8) from selected.rawEq, crcTrace]
    change (chunkBytes s.place.input position (nextWidth s position)).toList.length = width at dataSize
    cases raw <;> simp [block, dataSize] <;> rfl

theorem replay_iteration {s : Invocation} {cpu : State} {position dst : Nat}
    (entry : Entry s) (images : CalleeImages s.place s.cpu.mem)
    (loop : LoopReady s cpu position dst) (more : position < s.place.input.size) :
    ∃ finish steps trace block, MachinePath s.place.code steps trace cpu finish ∧ steps ≤ iterationBound ∧
      IterationResult s cpu finish position dst block := by
  obtain ⟨finish, count, trace, block, path, limit, fields, _⟩ :=
    replay_iteration_observed entry images loop more
  exact ⟨finish, count, trace, block, path, limit, fields⟩

end Snappy.FrameCompress.ARM64
