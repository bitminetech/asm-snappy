import SnappyProofs.Uncompress.ARM64GuardResult
import SnappyProofs.Uncompress.ARM64BlockArguments
import SnappyProofs.UncompressBlock.ARM64Permissions

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (CallEntry sourceSpan outputSpan sourceBase sourceSize outputBase
  outputSize OutputByte CodeByte SourceHeaderByte OutputHeaderByte SourceByte perm_bytes stable_bytes)
open Snappy.ReadLength.ARM64 (Region)
open Snappy.GetUncompressedLength.ARM64 (StackReadable StackWritable
  storeStack_permissions storeStack_stillReadable stored_stack_cells_outside disjointOffsets)
open SnappyProofs.ARM64Memory

theorem decoder_changes {s : Invocation} {state : State} {declared used : Nat}
    (setup : DecodeReady s state declared used) :
    CellsWithin (frameRegion s) s.cpu.mem (calledBlock s.cpu.pc state).mem := by
  apply setup.framed.trans
  rw [calledBlock_mem]
  refine ⟨?_, storeStack_permissions _ _ _, storeStack_stillReadable _ _ _⟩
  intro addr outside
  apply stored_stack_cells_outside
  intro row member i hi same
  have bounded : row.1 + 8 ≤ 128 := by
    simp only [decoderStores, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> dsimp only <;> decide
  apply outside
  refine ⟨row.1 + i, by change row.1 + i < 128; omega, ?_⟩
  rw [same, setup.stack, BitVec.ofNat_add, BitVec.add_assoc]

theorem reaches_block_shape {s : Invocation} {state : State} {declared used : Nat} (entry : Entry s)
    (setup : DecodeReady s state declared used) :
    Shaped s.cpu.pc (callerAddresses s) [22, 23, 24, 25, 26, 27, 28, 29, 30]
      state (calledBlock s.cpu.pc state) ∧
      Loaded s.cpu.pc (calledBlock s.cpu.pc state).mem := by
  have alignment : state.spAligned = true := by
    rw [State.spAligned, setup.stack]
    have same : (frameRegion s).base &&& 15#64 = 0#64 := initial_frame_aligned entry
    rw [same]
    rfl
  have readable : StackReadable state.mem state.sp := by
    intro offset within
    rw [setup.stack]
    exact setup.framed.readable _ _ (entry.frameRead offset within)
  have writable : StackWritable state.mem state.sp := by
    intro offset within
    rw [setup.stack, setup.framed.canWrite]
    exact entry.frameWrite offset within
  have apart : StackCodeSeparate s.cpu.pc state.sp := setup.stack.symm ▸ stack_code_separate entry
  exact prepare_decoder_shape setup.image setup.running setup.pc alignment readable writable apart setup.stack

theorem reaches_block {s : Invocation} {state : State} {declared used : Nat} (entry : Entry s)
    (setup : DecodeReady s state declared used) :
    ∃ events, WrapperSteps s.cpu.pc 9 events state (calledBlock s.cpu.pc state) ∧
      Loaded s.cpu.pc (calledBlock s.cpu.pc state).mem := by
  obtain ⟨shape, loaded⟩ := reaches_block_shape entry setup
  exact ⟨_, shape, loaded⟩

structure DecoderLayout (s : Invocation) (state : State) (declared used : Nat) : Prop where
  inputSpan : sourceSpan state = (readerSpan s).base
  outputSpan : outputSpan state = (readerResult s).base
  inputBase : sourceBase state = s.input.base + BitVec.ofNat 64 used
  inputSize : sourceSize state = s.bytes.toList.length - used
  outBase : outputBase state = s.outputBase + 24#64
  outSize : outputSize state = declared
  link : state.readReg64 .lr = s.cpu.pc + 124#64
  stack : state.sp = (frameRegion s).base

theorem decoder_layout {s : Invocation} {state : State} {declared used : Nat}
    (setup : DecodeReady s state declared used)
    (parsed : readerAnswer s = some (declared, used)) :
    DecoderLayout s (calledBlock s.cpu.pc state) declared used := by
  let cpu := calledBlock s.cpu.pc state
  obtain ⟨p0, p1, _, link, stack, _⟩ := calledBlock_registers s.cpu.pc state
  obtain ⟨src, count, dst, room⟩ := span_layout s.cpu.pc state
  have inputPtr : sourceSpan cpu = (readerSpan s).base := by
    change cpu.readReg64 .x0 = _
    rw [p0, setup.stack]
    rfl
  have outputPtr : outputSpan cpu = (readerResult s).base := by
    change cpu.readReg64 .x1 = _
    rw [p1, setup.stack]
    rfl
  have bounds := Snappy.ReadLength.reference_result_invariants parsed
  have pos : (BitVec.ofNat 64 used).toNat = used := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : used < 2 ^ 64)]
  refine ⟨inputPtr, outputPtr, ?_, ?_, ?_, ?_, link, stack.trans setup.stack⟩
  · change cpu.mem.read64 (cpu.readReg64 .x0) = _
    rw [p0, src, blockBaseWord, setup.sourceWord, setup.consumed]
  · change (cpu.mem.read64 (cpu.readReg64 .x0 + 8#64)).toNat = _
    rw [p0, BitVec.add_assoc, show 96#64 + 8#64 = 104#64 by rfl, count, blockCountWord, setup.consumed,
      BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 used).toNat ≤ _; rw [setup.countWord, pos]; exact bounds.2.2.2), setup.countWord, pos]
  · change cpu.mem.read64 (cpu.readReg64 .x1) = _
    rw [p1, dst, setup.outputReg]
  · change (cpu.mem.read64 (cpu.readReg64 .x1 + 8#64)).toNat = _
    rw [p1, BitVec.add_assoc, show 112#64 + 8#64 = 120#64 by rfl, room, setup.length,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : declared < 2 ^ 64)]

theorem source_suffix_byte {s : Invocation} {state : State} {declared used : Nat}
    (entry : Entry s) (parsed : readerAnswer s = some (declared, used))
    (setup : DecodeReady s state declared used) {index : Nat}
    (within : index < s.bytes.toList.length - used) :
    let cpu := calledBlock s.cpu.pc state
    let address := sourceBase cpu + BitVec.ofNat 64 index
    cpu.mem.canRead address 1 = true ∧
      UInt8.ofBitVec (cpu.mem.read8 address) =
        s.bytes.toList[used + index]'(by omega) := by
  let cpu := calledBlock s.cpu.pc state
  have i : used + index < s.bytes.toList.length := by omega
  have inputFit : s.bytes.toList.length ≤ s.input.size := by
    rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
    exact entry.countFits
  let byte := s.bytes.toList[used + index]'i
  have found : s.bytes.toList[used + index]? = some byte := by simp [byte, i]
  have original := entry.data (used + index) byte found
  have layout := decoder_layout setup parsed
  have addr : sourceBase cpu + BitVec.ofNat 64 index = s.input.base + BitVec.ofNat 64 (used + index) := by
    rw [layout.inputBase, BitVec.ofNat_add, BitVec.add_assoc]
  have effect := decoder_changes setup
  have cells : cpu.mem.cells (s.input.base + BitVec.ofNat 64 (used + index)) =
      s.cpu.mem.cells (s.input.base + BitVec.ofNat 64 (used + index)) := effect.outside_region (other := s.input) (entry.valid _ (by simp))
    (entry.valid _ (by simp [immutableRegions])) (entry.stackSeparate _ (by simp [immutableRegions]))
    (show used + index < s.input.size by omega)
  change cpu.mem.canRead (sourceBase cpu + BitVec.ofNat 64 index) 1 = true ∧
    UInt8.ofBitVec (cpu.mem.read8 (sourceBase cpu + BitVec.ofNat 64 index)) = byte
  rw [addr]
  refine ⟨effect.readable _ _ original.1, ?_⟩
  apply UInt8.eq_iff_toBitVec_eq.mpr
  simpa only [UInt8.toBitVec_ofBitVec, Memory.read8, cells] using original.2

theorem decoder_reads_suffix {s : Invocation} {state : State} {declared used : Nat}
    (entry : Entry s) (parsed : readerAnswer s = some (declared, used))
    (setup : DecodeReady s state declared used) :
    Snappy.UncompressBlock.ARM64.sourceBytes (calledBlock s.cpu.pc state) = s.bytes.toList.drop used := by
  let cpu := calledBlock s.cpu.pc state
  have layout := decoder_layout setup parsed
  have size : s.bytes.toList.length - used = (s.bytes.toList.drop used).length := by simp
  unfold Snappy.UncompressBlock.ARM64.sourceBytes
  rw [layout.inputSize]
  apply List.ext_getElem
  · simp
  · intro i pi di
    have fits : i < s.bytes.toList.length - used := by
      simpa only [List.length_map, List.length_range] using pi
    have byte := (source_suffix_byte entry parsed setup fits).2
    simpa only [List.getElem_map, List.getElem_range, List.getElem_drop, Nat.add_comm] using byte

end Snappy.Uncompress.ARM64
