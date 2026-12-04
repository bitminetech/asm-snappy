import SnappyProofs.Uncompress.ARM64BlockEntry

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (CallEntry sourceSpan outputSpan sourceBase sourceSize outputBase
  outputSize OutputByte CodeByte SourceHeaderByte OutputHeaderByte SourceByte perm_bytes stable_bytes)
open Snappy.ReadLength.ARM64 (Region)
open Snappy.GetUncompressedLength.ARM64 (disjointOffsets)
open SnappyProofs.ARM64Memory

theorem bytes_disjoint {left right : Region} (lvalid : left.valid) (rvalid : right.valid)
    (apart : left.disjoint right) {address : Addr} (one : ByteIn left address) (two : ByteIn right address) :
    False := by
  obtain ⟨i, il, same⟩ := one
  obtain ⟨j, jr, other⟩ := two
  exact disjointOffsets lvalid rvalid apart il jr (same.symm.trans other)

private theorem offset_aligned {s : Invocation} (entry : Entry s) {offset : Nat}
    (inside : offset < 128) (aligned : offset % 8 = 0) :
    ((frameRegion s).base + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  rw [slot_nat entry inside]
  have frame := frame_alignment entry
  omega

theorem read_bytes (memory : Memory) (base : Addr) (count : Nat) :
    memory.canRead base count = true ↔
      ∀ index < count, memory.canRead (base + BitVec.ofNat 64 index) 1 = true := by
  rw [Memory.canRead, Bool.and_eq_true, perm_bytes, stable_bytes]
  constructor
  · intro ⟨permissions, stable⟩ i within
    simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, permissions i within, stable i within]
  · intro readable
    constructor <;> intro i within
    · have byte := readable i within
      simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at byte
      exact byte.1
    · have byte := readable i within
      simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at byte
      exact byte.2

private theorem read_pair (memory : Memory) (base : Addr)
    (low : memory.canRead base 8 = true) (high : memory.canRead (base + 8#64) 8 = true) :
    memory.canRead base 16 = true := by
  apply (read_bytes _ _ _).mpr
  intro index within
  by_cases first : index < 8
  · exact (read_bytes _ _ _).mp low index first
  · have lane := Nat.sub_add_cancel (show 8 ≤ index by omega)
    have atByte := (read_bytes _ _ _).mp high (index - 8) (by omega)
    have address : (base + 8#64) + BitVec.ofNat 64 (index - 8) = base + BitVec.ofNat 64 index := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add, Nat.add_comm 8, lane]
    rwa [address] at atByte

private theorem source_suffix_grant {s : Invocation} {state : State} {declared used : Nat}
    (entry : Entry s) (parsed : readerAnswer s = some (declared, used))
    (ready : DecodeReady s state declared used) :
    let cpu := calledBlock s.cpu.pc state
    cpu.mem.canRead (sourceBase cpu) (sourceSize cpu) = true := by
  let cpu := calledBlock s.cpu.pc state
  have layout := decoder_layout ready parsed
  change cpu.mem.canRead (sourceBase cpu) (sourceSize cpu) = true
  apply (read_bytes _ _ _).mpr
  intro index within
  have len : index < s.bytes.toList.length - used := by rwa [layout.inputSize] at within
  exact (source_suffix_byte entry parsed ready len).1

theorem write_window {s : Invocation} (entry : Entry s)
    {memory : Memory} (permissions : ∀ address, memory.perm address = s.cpu.mem.perm address)
    {offset width : Nat} (fits : offset + width ≤ s.capacity) :
    memory.canWrite (s.outputBase + BitVec.ofNat 64 offset) width = true := by
  apply (perm_bytes _ _ _ _).mpr
  intro index within
  rw [permissions, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (perm_bytes _ _ _ _).mp entry.writeOutput (offset + index) (by omega)

private theorem read_window {s : Invocation} (entry : Entry s)
    {memory : Memory} (permissions : ∀ address, memory.perm address = s.cpu.mem.perm address)
    {offset width : Nat} (fits : offset + width ≤ s.capacity) :
    memory.allPerm (·.r) (s.outputBase + BitVec.ofNat 64 offset) width = true := by
  apply (perm_bytes _ _ _ _).mpr
  intro index within
  rw [permissions, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (perm_bytes _ _ _ _).mp entry.readOutput (offset + index) (by omega)

theorem source_inside {s : Invocation} {state : State} {declared used : Nat}
    (entry : Entry s) (layout : DecoderLayout s state declared used)
    {address : Addr} (source : SourceByte state address) : ByteIn s.input address := by
  obtain ⟨i, fit, same⟩ := source
  rw [layout.inputSize] at fit
  have n : s.bytes.toList.length ≤ s.input.size := by
    rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
    exact entry.countFits
  refine ⟨used + i, by omega, ?_⟩
  rw [same, layout.inputBase, BitVec.ofNat_add, BitVec.add_assoc]

theorem output_inside {s : Invocation} {state : State} {declared used : Nat}
    (entry : Entry s) (ready : 24 + declared ≤ s.capacity) (layout : DecoderLayout s state declared used)
    {address : Addr} (out : OutputByte state address) : ByteIn (outputRegion s) address := by
  obtain ⟨i, fit, same⟩ := out
  rw [layout.outSize] at fit
  refine ⟨24 + i, ?_, ?_⟩
  · change 24 + i < s.outputExtent
    have room := entry.capacityFits
    omega
  · rw [same, layout.outBase, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

theorem stack_header {s : Invocation} {state : State} {declared used : Nat}
    (layout : DecoderLayout s state declared used) {address : Addr}
    (header : SourceHeaderByte state address ∨ OutputHeaderByte state address) :
    ByteIn (frameRegion s) address := by
  rcases header with ⟨i, within, same⟩ | ⟨i, within, same⟩
  · refine ⟨96 + i, by change 96 + i < 128; omega, ?_⟩
    rw [same, layout.inputSpan, readerSpan, BitVec.ofNat_add, BitVec.add_assoc]
  · refine ⟨112 + i, by change 112 + i < 128; omega, ?_⟩
    rw [same, layout.outputSpan, readerResult, BitVec.ofNat_add, BitVec.add_assoc]

private theorem returned_outside (base : Addr) (state : State)
    (pc : state.pc = blockBase base) (link : state.readReg64 .lr = base + 124#64) :
    ¬ CodeByte state (state.readReg64 (.gpr 30)) := by
  rintro ⟨index, inside, same⟩
  change index < 380 at inside
  change state.readReg64 .lr = state.pc + BitVec.ofNat 64 index at same
  rw [link, pc, blockBase, BitVec.sub_eq_add_neg, BitVec.add_assoc] at same
  have canceled := (BitVec.add_right_inj base).mp same
  have plus := congrArg (· + 1776#64) canceled
  have arithmetic : (-1776#64 + BitVec.ofNat 64 index) + 1776#64 = BitVec.ofNat 64 index := by
    rw [BitVec.add_comm (-1776#64), BitVec.add_assoc, show (-1776#64) + 1776#64 = 0#64 by decide, BitVec.add_zero]
  change 124#64 + 1776#64 = (-1776#64 + BitVec.ofNat 64 index) + 1776#64 at plus
  rw [arithmetic] at plus
  have numbers := congrArg BitVec.toNat plus
  change 1900 = (BitVec.ofNat 64 index).toNat at numbers
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : index < 2 ^ 64)] at numbers
  omega

private theorem decoder_image {s : Invocation} {state : State} {declared used : Nat}
    (entry : Entry s) (ready : DecodeReady s state declared used) :
    Snappy.UncompressBlock.ARM64.ImageLoaded (blockBase s.cpu.pc) (calledBlock s.cpu.pc state).mem := by
  let cpu := calledBlock s.cpu.pc state
  have stable := decoder_changes ready
  intro index inside
  let code := decoderRegion s
  let pc := code.base + BitVec.ofNat 64 (4 * index)
  obtain ⟨aligned, executable, word⟩ := entry.decoderImage index inside
  refine ⟨aligned, (stable.canExec pc 4).trans executable, ?_⟩
  refine (read32_eq_of_cells cpu.mem s.cpu.mem pc ?_).trans word
  intro lane within
  change cpu.mem.cells (code.base + BitVec.ofNat 64 (4 * index) + BitVec.ofNat 64 lane) = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply stable.outside_region (other := code) (entry.valid _ (by simp))
    (entry.valid _ (by simp [code, immutableRegions])) (entry.stackSeparate _ (by simp [code, immutableRegions]))
  change 4 * index + lane < 380
  change index < 95 at inside
  omega

set_option maxHeartbeats 5000000 in
theorem decoder_entry {s : Invocation} {state : State} {declared used : Nat}
    (entry : Entry s) (parsed : readerAnswer s = some (declared, used))
    (ready : DecodeReady s state declared used) :
    CallEntry (calledBlock s.cpu.pc state) := by
  let cpu := calledBlock s.cpu.pc state
  have layout := decoder_layout ready parsed
  have changes := decoder_changes ready
  have codeValid := entry.valid (decoderRegion s) (by simp [immutableRegions])
  have outValid := entry.valid (outputRegion s) (by simp)
  have inValid := entry.valid s.input (by simp [immutableRegions])
  have stackValid := entry.valid (frameRegion s) (by simp)
  have spanValid := slot_valid entry (offset := 96) (by decide)
  have resultValid := slot_valid entry (offset := 112) (by decide)
  have wrapper : ∃ wrapperEvents, WrapperSteps s.cpu.pc 9 wrapperEvents state cpu ∧ Loaded s.cpu.pc cpu.mem :=
    reaches_block entry ready
  obtain ⟨_, _, wrapperImage⟩ := wrapper
  obtain ⟨linkAligned, linkExecutable, _⟩ := wrapperImage ⟨31, by decide⟩
  refine ⟨ready.running, decoder_image entry ready, codeValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    source_suffix_grant entry parsed ready, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [layout.inputSpan]
    exact offset_aligned entry (offset := 96) (by decide) (by decide)
  · rw [layout.outputSpan]
    exact offset_aligned entry (offset := 112) (by decide) (by decide)
  · rw [layout.inputSpan]
    exact spanValid
  · rw [layout.outputSpan]
    exact resultValid
  · rw [layout.inputSpan]
    apply changes.readable
    apply read_pair
    · exact entry.frameRead 96 (by decide)
    · change s.cpu.mem.canRead ((frameRegion s).base + 96#64 + 8#64) 8 = true
      rw [BitVec.add_assoc, show 96#64 + 8#64 = 104#64 by rfl]
      exact entry.frameRead 104 (by decide)
  · rw [layout.outputSpan]
    apply changes.readable
    apply read_pair
    · exact entry.frameRead 112 (by decide)
    · change s.cpu.mem.canRead ((frameRegion s).base + 112#64 + 8#64) 8 = true
      rw [BitVec.add_assoc, show 112#64 + 8#64 = 120#64 by rfl]
      exact entry.frameRead 120 (by decide)
  · rw [layout.inputBase, layout.inputSize, BitVec.toNat_add, BitVec.toNat_ofNat]
    have parsedBounds := Snappy.ReadLength.reference_result_invariants parsed
    have bytesLength : s.bytes.toList.length = s.bytes.size := by
      rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
    have noWrap := entry.inputNoWrap
    rw [Nat.mod_eq_of_lt (by omega : used < 2^64), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [layout.outBase, layout.outSize, BitVec.toNat_add]
    have noWrap := entry.outputNoWrap
    have capacity := ready.capacity
    change (s.outputBase.toNat + 24) % 2^64 + declared < 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [layout.outBase, layout.outSize]
    exact read_window entry changes.perm (offset := 24) ready.capacity
  · rw [layout.outBase, layout.outSize]
    exact write_window entry changes.perm (offset := 24) ready.capacity
  · intro addr written adversary
    have output := output_inside entry ready.capacity layout written
    rcases adversary with code | hIn | hOut | input
    · exact bytes_disjoint outValid codeValid (entry.outputSeparate _ (by simp [immutableRegions])) output code
    · exact bytes_disjoint stackValid outValid (entry.stackSeparate _ (by simp)) (stack_header layout (.inl hIn)) output
    · exact bytes_disjoint stackValid outValid (entry.stackSeparate _ (by simp)) (stack_header layout (.inr hOut)) output
    · exact bytes_disjoint outValid inValid (entry.outputSeparate _ (by simp [immutableRegions]))
        output (source_inside entry layout input)
  · rw [layout.stack]
    exact frame_alignment entry
  · change (cpu.readReg64 .lr).toNat % 4 = 0
    rw [layout.link]
    exact linkAligned
  · change cpu.mem.canExec (cpu.readReg64 .lr) 4 = true
    rw [layout.link]
    exact linkExecutable
  · exact returned_outside s.cpu.pc cpu rfl layout.link

end Snappy.Uncompress.ARM64
