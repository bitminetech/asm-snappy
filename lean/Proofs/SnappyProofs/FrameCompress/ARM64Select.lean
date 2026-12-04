import SnappyProofs.FrameCompress.ARM64Emit
import SnappyProofs.FrameCompress.ARM64EncodedEffects

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.CompressBlock.ARM64 (CallResult callOutput)
open Snappy.GetUncompressedLength.ARM64 (disjointOffsets)

private theorem lowWord (memory : Memory) (address : Addr) :
    (memory.read64 address).setWidth 32 = memory.read32 address := by
  simp only [Memory.read64, Memory.read32]
  apply BitVec.eq_of_getLsbD_eq
  intro i within
  simp only [BitVec.getLsbD_setWidth, within, decide_true, Bool.true_and, BitVec.getLsbD_append]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  omega

private theorem wordOffsetApart (base : Addr) (left right : Nat)
    (low : left + 8 ≤ right) (high : right + 8 ≤ 128) :
    ∀ i < 8, ∀ j < 8, base + BitVec.ofNat 64 left + BitVec.ofNat 64 i ≠
      base + BitVec.ofNat 64 right + BitVec.ofNat 64 j := by
  intro i hi j hj same
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at same
  have w := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at w
  omega

theorem encoded_threshold {width : Nat} {cpu : State}
    (size : (cpu.readReg64 .x25).toNat = width) :
    (compressedThreshold cpu).toNat = width - width / 8 := by
  have quotient : (cpu.readReg64 .x25 >>> 3).toNat = width / 8 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, size]
  have smaller : (cpu.readReg64 .x25 >>> 3) ≤ cpu.readReg64 .x25 := by
    change (cpu.readReg64 .x25 >>> 3).toNat ≤ (cpu.readReg64 .x25).toNat
    rw [quotient, size]
    exact Nat.div_le_self _ _
  rw [compressedThreshold, BitVec.toNat_sub_of_le smaller, size, quotient]

set_option maxRecDepth 30000 in
private theorem surviving_checksum {s : Invocation} {cpu afterChecksum ready finish : State} {position width : Nat}
    {bytes : ByteArray} {count : Nat} {trace : List Snappy.CompressBlock.ARM64.Access}
    (entry : Entry s) (chunk : ChunkWork s cpu position width)
    (checked : ChecksumComplete s cpu afterChecksum position width)
    (prepared : PreparedEncoder s afterChecksum ready position width)
    (result : CallResult (blockBase s.place.code) ready finish bytes count trace)
    (stack : finish.sp = stackFloor s.cpu) :
    finish.mem.read32 (checksumAt finish) = (EthLib.Networking.Snappy.maskedCrc
      (chunkBytes s.place.input position width)).toBitVec := by
  let digest := (EthLib.Networking.Snappy.maskedCrc (chunkBytes s.place.input position width)).toBitVec
  have checksumSP := checked.stack.trans chunk.checksum.saved
  have lowered : afterChecksum.mem.read64 (checksumAt afterChecksum) = digest.zeroExtend 64 := by
    rw [checked.checksum]
    simp only [checksumAt, checked.stack, write64_read64_same]
    rfl
  have stable : ready.mem.read64 (checksumAt afterChecksum) = afterChecksum.mem.read64 (checksumAt afterChecksum) := by
    rw [prepared.memory, checksumAt, blockCursorSlot, write64_read64_outside]
    · apply read64_eq_of_cells
      intro i within
      apply writePreambleBytes_outside
      intro j used
      rw [checksumSP, BitVec.add_assoc (stackFloor s.cpu), BitVec.add_assoc s.place.scratch.base]
      change stackFloor s.cpu + (BitVec.ofNat 64 112 + BitVec.ofNat 64 i) ≠
        s.place.scratch.base + (BitVec.ofNat 64 blockOffset + BitVec.ofNat 64 j)
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      have cap := chunk.capacity
      have room := entry.scratchFits
      have len := prepared.grants.preLength
      exact disjointOffsets (entry.region_valid (frameRegion s) (by simp))
        (entry.region_valid s.place.scratch (by simp)) (entry.stackSeparate s.place.scratch (by simp))
        (i := 112 + i) (j := blockOffset + j) (by change 112 + i < 128; omega)
        (by change 32776 + j < s.place.scratch.size; change 109272 ≤ s.place.scratchCapacity at cap; omega)
    · exact wordOffsetApart afterChecksum.sp 112 120 (by decide) (by decide)
  have effects := after_block_effects entry prepared.grants result
  have remains : finish.mem.read64 (checksumAt finish) = ready.mem.read64 (checksumAt afterChecksum) := by
    simp only [checksumAt, stack, checksumSP]
    apply read64_eq_of_cells
    intro i within
    rw [BitVec.add_assoc (stackFloor s.cpu)]
    have seen := effects.stack (112 + i) (by omega)
    simpa only [BitVec.ofNat_add] using seen
  rw [← lowWord, remains, stable, lowered]
  simp only [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  rfl

structure SelectedChunk (s : Invocation) (cpu selected : State) (position width dst : Nat)
    (encoded : ByteArray) (rawChoice : Bool) : Prop where
  rawEq : rawChoice = decide
    (¬(Snappy.FrameCompress.preamble width ++ encoded.toList).length < width - width / 8)
  grants : OutputChunkReady s selected rawChoice (if rawChoice then position else blockOffset) dst
    (if rawChoice then (chunkBytes s.place.input position width).toList
      else Snappy.FrameCompress.preamble width ++ encoded.toList)
  checksum : (selected.readReg64 .x11).setWidth 32 =
    (EthLib.Networking.Snappy.maskedCrc (chunkBytes s.place.input position width)).toBitVec
  mem : selected.mem = cpu.mem
  sp : selected.sp = cpu.sp
  keep : Protected s selected.mem
  registers : ∀ i : BitVec 5, i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 →
    selected.readReg64 (.gpr i) = cpu.readReg64 (.gpr i)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem replay_select_observed {s : Invocation} {cpu afterChecksum ready finish : State} {position width dst : Nat}
    {encoded : ByteArray} {count : Nat} {trace : List Snappy.CompressBlock.ARM64.Access}
    (entry : Entry s) (images : CalleeImages s.place s.cpu.mem)
    (chunk : ChunkWork s cpu position width) (checked : ChecksumComplete s cpu afterChecksum position width)
    (prepared : PreparedEncoder s afterChecksum ready position width)
    (result : CallResult (blockBase s.place.code) ready finish encoded count trace)
    (pc : finish.pc = s.place.code + 252#64) (output : cpu.readReg64 .x24 = targetOffset s.place dst)
    (capacity : dst + 8 + width ≤ s.place.outputCapacity) :
    ∃ selected raw, LocalPath s.place.code 6
      (Schedule.representation s.place.code (stackFloor s.cpu)) finish selected ∧
      SelectedChunk s finish selected position width dst encoded raw := by
  let bytes := chunkBytes s.place.input position width
  let block := Snappy.FrameCompress.preamble width ++ encoded.toList
  have sourceFits := chunk.checksum.fits
  have inputFits := entry.inputFits
  have dataSize : bytes.toList.length = width := by
    rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
    exact chunkBytes_size sourceFits
  have blockSize : block.length = (Snappy.FrameCompress.preamble width).length + encoded.size := by
    simp only [block, List.length_append, EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
  let raw := decide (¬block.length < width - width / 8)
  have capped := block_result_bound entry prepared.grants result
  have budget := scratch_fits chunk.maximum
  have slab := chunk.capacity
  have physical := entry.scratchFits
  have prefixSize := prepared.grants.preLength
  have spanBound : blockOffset + block.length ≤ s.place.scratch.size := by omega
  have rawLength : (BitVec.ofNat 64 width).toNat = width := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := chunk.maximum; omega)]
  have blockLength : (BitVec.ofNat 64 block.length).toNat = block.length := by
    have space := entry.mapped s.place.scratch (by simp)
    unfold SupportedExtent at space
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have keepReg (i : BitVec 5) (upper : 19 ≤ i.toNat) (outside : i ≠ 30#5) :
      finish.readReg64 (.gpr i) = cpu.readReg64 (.gpr i) := by
    have kept := result.runs.abi.registers i (by
      change decide (i.toNat < 18 ∧ i ≠ 1 ∧ i ≠ 2) = false
      simp [show ¬i.toNat < 18 by omega])
    have same : finish.readReg64 (.gpr i) = ready.readReg64 (.gpr i) := by
      simp [State.readReg64, RegFile.read, kept]
    exact same.trans ((prepared.registers i upper outside).trans (checked.registers i upper outside))
  have x19 : finish.readReg64 .x19 = s.place.source.base :=
    (keepReg 19 (by decide) (by decide)).trans chunk.checksum.source
  have x23 : finish.readReg64 .x23 = BitVec.ofNat 64 position :=
    (keepReg 23 (by decide) (by decide)).trans chunk.checksum.cursor
  have x24 : finish.readReg64 .x24 = targetOffset s.place dst :=
    (keepReg 24 (by decide) (by decide)).trans output
  have x25 : finish.readReg64 .x25 = BitVec.ofNat 64 width :=
    (keepReg 25 (by decide) (by decide)).trans chunk.checksum.count
  have x26 : finish.readReg64 .x26 = s.place.scratch.base + BitVec.ofNat 64 blockOffset :=
    (keepReg 26 (by decide) (by decide)).trans chunk.block
  have stack : finish.sp = stackFloor s.cpu :=
    (congrArg State.sp result.runs.abi.stable).trans prepared.grants.current
  have slot : finish.mem.read64 (blockCursorSlot finish) =
      s.place.scratch.base + BitVec.ofNat 64 (blockOffset + block.length) := by
    rw [blockCursorSlot, stack, ← prepared.grants.current, ← prepared.grants.cursor, result.cursor,
      prepared.grants.initialOut, blockSize, ← Nat.add_assoc, BitVec.ofNat_add _ encoded.size, BitVec.add_assoc]
  have compressed : compressedLength finish = BitVec.ofNat 64 block.length := by
    rw [compressedLength, slot, x26, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_comm _ (BitVec.ofNat 64 block.length)]
    exact BitVec.add_sub_cancel _ _
  have canCursor : finish.mem.canRead (blockCursorSlot finish) 8 = true := by
    rw [blockCursorSlot, stack, ← prepared.grants.current]
    exact encoder_readable result.runs _ _ (prepared.grants.stack 120 (by decide))
  have canChecksum : finish.mem.canRead (checksumAt finish) 4 = true := by
    have eight : finish.mem.canRead (checksumAt finish) 8 = true := by
      rw [checksumAt, stack, ← prepared.grants.current]
      exact encoder_readable result.runs _ _ (prepared.grants.stack 112 (by decide))
    unfold Memory.canRead at eight ⊢
    rw [Bool.and_eq_true] at eight ⊢
    refine ⟨by simpa using allPerm_slice eight.1 0 4 (by decide), ?_⟩
    have shorten {a : Addr} {count size : Nat} (known : finish.mem.allNoLazyFree a count = true)
        (smaller : size ≤ count) : finish.mem.allNoLazyFree a size = true := by
      induction count generalizing a size with
      | zero =>
        obtain rfl : size = 0 := by omega
        rfl
      | succ count ih =>
        cases size with
        | zero => rfl
        | succ size =>
          rw [Memory.allNoLazyFree, Bool.and_eq_true] at known ⊢
          exact ⟨known.1, ih known.2 (by omega)⟩
    exact shorten eight.2 (by decide)
  have effects := after_block_effects entry prepared.grants result
  obtain ⟨selected, acted, choice⟩ :=
    replay_representation_observed (effects.keep.wrapper_image entry) result.running pc (entry.frame_sp_aligned stack)
      canCursor canChecksum
  rw [stack] at acted
  have threshold := encoded_threshold (by rw [x25, rawLength])
  have choicePC : selected.pc = s.place.code + (if raw then 344#64 else 276#64) := by
    rw [choice.pc, compressed, blockLength, threshold]
    by_cases choose : block.length < width - width / 8 <;> simp [raw, choose]
  have region : Protected s selected.mem := choice.mem ▸ effects.keep
  have selectedWidth : selected.readReg64 .x25 = BitVec.ofNat 64 width :=
    (choice.registers 25 (by decide) (by decide) (by decide)).trans x25
  have selectedChecksum :
      (selected.readReg64 .x11).setWidth 32 = (EthLib.Networking.Snappy.maskedCrc bytes).toBitVec := by
    rw [choice.checksum, surviving_checksum entry chunk checked prepared result stack]
    simp only [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rfl
  have px19 : selected.readReg64 .x19 = s.place.source.base :=
    (choice.registers 19 (by decide) (by decide) (by decide)).trans x19
  have px23 : selected.readReg64 .x23 = BitVec.ofNat 64 position :=
    (choice.registers 23 (by decide) (by decide) (by decide)).trans x23
  have px26 : selected.readReg64 .x26 = s.place.scratch.base + BitVec.ofNat 64 blockOffset :=
    (choice.registers 26 (by decide) (by decide) (by decide)).trans x26
  have cursor := (choice.registers 24 (by decide) (by decide) (by decide)).trans x24
  by_cases choose : block.length < width - width / 8
  · have choiceBit : raw = false := by simp [raw, choose]
    have goal : OutputChunkReady s selected false blockOffset dst block := by
      refine ⟨by simpa only [choiceBit] using choicePC, region.wrapper_image entry,
        choice.live.trans result.running, px26, ?_, cursor, spanBound, by omega, ?_, region.permissions⟩
      · change (selected.readReg64 .x9).toNat = block.length
        rw [choice.length, compressed, blockLength]
      · intro i within
        change selected.mem.read8 (selected.readReg64 .x26 + BitVec.ofNat 64 i) = (block[i]'within).toBitVec ∧
          selected.mem.canRead (selected.readReg64 .x26 + BitVec.ofNat 64 i) 1 = true
        rw [choice.mem, px26, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact encoded_bytes_view entry images prepared result i within
    exact ⟨selected, false, acted, ⟨choiceBit.symm, goal, selectedChecksum, choice.mem,
      choice.sp, region, choice.registers⟩⟩
  · have choiceBit : raw = true := by simp [raw, choose]
    have room : position + bytes.toList.length ≤ s.place.source.size := by rw [dataSize]; omega
    have available : dst + 8 + bytes.toList.length ≤ s.place.outputCapacity := by rw [dataSize]; exact capacity
    have goal : OutputChunkReady s selected true position dst bytes.toList := by
      refine ⟨by simpa only [choiceBit] using choicePC, region.wrapper_image entry,
        choice.live.trans result.running, ?_, ?_, cursor, room, available, ?_, region.permissions⟩
      · change selected.readReg64 .x19 + selected.readReg64 .x23 = _
        rw [px19, px23]
        rfl
      · change (selected.readReg64 .x25).toNat = bytes.toList.length
        rw [selectedWidth, rawLength, dataSize]
      · intro i within
        change selected.mem.read8 (selected.readReg64 .x19 + selected.readReg64 .x23 + BitVec.ofNat 64 i) =
          (bytes.toList[i]'within).toBitVec ∧
          selected.mem.canRead (selected.readReg64 .x19 + selected.readReg64 .x23 + BitVec.ofNat 64 i) 1 = true
        rw [choice.mem, px19, px23]
        have valid : i < bytes.data.toList.length := by simpa only [EthLib.Base.toList_eq_data_toList] using within
        have read := (effects.keep.source entry).payload position width
        have value := read.readByte i valid
        have grant := (effects.keep.source entry).read_span (position + i) 1 (by
          rw [dataSize] at within
          omega)
        simpa only [sourceOffset, BitVec.add_assoc, ← BitVec.ofNat_add, EthLib.Base.toList_eq_data_toList]
          using And.intro value grant
    exact ⟨selected, true, acted, ⟨choiceBit.symm, goal, selectedChecksum, choice.mem,
      choice.sp, region, choice.registers⟩⟩

theorem replay_select {s : Invocation} {cpu afterChecksum ready finish : State} {position width dst : Nat}
    {encoded : ByteArray} {count : Nat} {trace : List Snappy.CompressBlock.ARM64.Access}
    (entry : Entry s) (images : CalleeImages s.place s.cpu.mem)
    (chunk : ChunkWork s cpu position width) (checked : ChecksumComplete s cpu afterChecksum position width)
    (prepared : PreparedEncoder s afterChecksum ready position width)
    (result : CallResult (blockBase s.place.code) ready finish encoded count trace)
    (pc : finish.pc = s.place.code + 252#64) (output : cpu.readReg64 .x24 = targetOffset s.place dst)
    (capacity : dst + 8 + width ≤ s.place.outputCapacity) :
    ∃ selected raw trace, LocalPath s.place.code 6 trace finish selected ∧
      SelectedChunk s finish selected position width dst encoded raw := by
  obtain ⟨selected, raw, path, fields⟩ :=
    replay_select_observed entry images chunk checked prepared result pc output capacity
  exact ⟨selected, raw, _, path, fields⟩

end Snappy.FrameCompress.ARM64
