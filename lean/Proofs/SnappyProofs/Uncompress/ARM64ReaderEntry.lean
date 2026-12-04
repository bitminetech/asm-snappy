import SnappyProofs.Uncompress.ARM64FrameEffects
import EthLib.Base.Proofs.ByteList

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.GetUncompressedLength.ARM64 (stackBase prelude prelude_placement makeSpan
  local_span_layout StackWritable)
open SnappyProofs.ARM64Memory

theorem reaches_reader_shape {s : Invocation} (entry : Entry s) :
    Shaped s.cpu.pc (callerAddresses s) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
      s.cpu (readerStart s).cpu ∧ Loaded s.cpu.pc (readerStart s).cpu.mem := by
  obtain ⟨startSteps, loaded⟩ := replay_prologue_shape entry
  let ready := prelude s.cpu
  have ⟨sp, pc, status, input, _⟩ := prelude_placement s.cpu
  have aligned : ready.spAligned = true := by
    rw [State.spAligned, show ready.sp = stackBase s.cpu from sp, initial_frame_aligned entry]
    rfl
  have writable : StackWritable ready.mem ready.sp := by
    intro off fits
    rw [show ready.sp = stackBase s.cpu from sp, prelude_changes.canWrite]
    exact entry.frameWrite off fits
  have address : ready.readReg64 .x0 = s.inputHeader := input.trans entry.inputPointer
  have off : ready.mem.canRead (ready.readReg64 .x0 + 8#64) 8 = true := by
    rw [address]
    exact prelude_changes.readable _ _ entry.headerReadOffset
  have count : ready.mem.canRead (ready.readReg64 .x0 + 16#64) 8 = true := by
    rw [address]
    exact prelude_changes.readable _ _ entry.headerReadCount
  have apart : StackCodeSeparate s.cpu.pc ready.sp := sp.symm ▸ stack_code_separate entry
  obtain ⟨call, image⟩ := prepare_reader_shape (s := ready) (view := callerAddresses s) loaded
    (status.trans entry.running) pc off count aligned writable apart sp address
  exact ⟨startSteps.append call, image⟩

theorem reaches_reader {s : Invocation} (entry : Entry s) :
    ∃ events, WrapperSteps s.cpu.pc 15 events s.cpu (readerStart s).cpu ∧
      Loaded s.cpu.pc (readerStart s).cpu.mem := by
  obtain ⟨shaped, image⟩ := reaches_reader_shape entry
  exact ⟨_, shaped, image⟩

private theorem frame_valid {s : Invocation} (entry : Entry s) : (frameRegion s).valid :=
  entry.valid (frameRegion s) (by simp)

theorem slot_valid {s : Invocation} (entry : Entry s) {offset : Nat} (fits : offset + 16 ≤ 128) :
    (⟨(frameRegion s).base + BitVec.ofNat 64 offset, 16⟩ : Region).valid := by
  obtain ⟨_, upper⟩ := containsOffset (frame_valid entry) (i := offset) (width := 16) fits (by decide)
  have valid := frame_valid entry
  change ((frameRegion s).base + BitVec.ofNat 64 offset).toNat + 16 ≤
    (frameRegion s).base.toNat + (frameRegion s).size at upper
  exact Nat.le_trans upper valid

private theorem slot_separate {s : Invocation} (entry : Entry s) {offset : Nat} (fits : offset + 16 ≤ 128)
    {region : Region} (separate : (frameRegion s).disjoint region) :
    (⟨(frameRegion s).base + BitVec.ofNat 64 offset, 16⟩ : Region).disjoint region := by
  obtain ⟨lower, upper⟩ := containsOffset (frame_valid entry) (i := offset) (width := 16) fits (by decide)
  rcases separate with empty | empty | before | afterRegion
  · change 128 = 0 at empty
    cases empty
  · exact Or.inr (Or.inl empty)
  · exact Or.inr (Or.inr (Or.inl (Nat.le_trans upper before)))
  · exact Or.inr (Or.inr (Or.inr (Nat.le_trans afterRegion lower)))

theorem slot_nat {s : Invocation} (entry : Entry s) {offset : Nat} (fits : offset < 128) :
    ((frameRegion s).base + BitVec.ofNat 64 offset).toNat =
      (frameRegion s).base.toNat + offset := by
  have extent := frame_valid entry
  unfold Region.valid at extent
  change (frameRegion s).base.toNat + 128 ≤ 2^64 at extent
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem frame_alignment {s : Invocation} (entry : Entry s) : (frameRegion s).base.toNat % 16 = 0 := by
  change (stackBase s.cpu).toNat % 16 = 0
  rw [stackBase, BitVec.toNat_sub_of_le entry.frameAboveZero]
  have aligned := entry.frameAligned
  change (s.cpu.sp.toNat - 128) % 16 = 0
  omega

private theorem slot_alignment {s : Invocation} (entry : Entry s) {offset : Nat}
    (fits : offset < 128) (aligned : offset % 8 = 0) :
    ((frameRegion s).base + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  rw [slot_nat entry fits]
  have frame := frame_alignment entry
  omega

private theorem no_reader_reentry (base : Addr) :
    Snappy.ReadLength.ARM64.Outside (readerBase base) (base + 60#64) := by
  intro site equal
  have offsets : ∀ site : Fin Snappy.ReadLength.Image.arm64Words.length,
      60#64 ≠ (-1872 : Addr) + BitVec.ofNat 64 (4 * site.val) := by decide +kernel
  apply offsets site
  exact (BitVec.add_right_inj base).mp (by simpa only [readerBase, BitVec.sub_eq_add_neg, BitVec.add_assoc] using equal)

private theorem reader_live_image {s : Invocation} (entry : Entry s) :
    Snappy.ReadLength.ARM64.HasImage (readerBase s.cpu.pc) (readerStart s).cpu.mem := by
  intro site
  obtain ⟨aligned, permission, bytes⟩ := entry.readerImage site
  let pc := readerBase s.cpu.pc + BitVec.ofNat 64 (4 * site.val)
  have stable : (readerStart s).cpu.mem.read32 pc = s.cpu.mem.read32 pc := by
    apply read32_eq_of_cells
    intro byte fit
    change _ = s.cpu.mem.cells (readerBase s.cpu.pc + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 byte)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply readerStart_changes.outside_region (other := readerRegion s) (frame_valid entry)
      (entry.valid _ (by simp [immutableRegions])) (entry.stackSeparate _ (by simp [immutableRegions]))
    have within : site.val < 24 := site.isLt
    change 4 * site.val + byte < 96
    omega
  exact ⟨aligned, (readerStart_changes.canExec pc 4).trans permission, stable.trans bytes⟩

theorem constructs_reader_span {s : Invocation} (entry : Entry s) :
    (readerStart s).cpu.mem.read64 (readerSpan s).base = s.input.base ∧
    ((readerStart s).cpu.mem.read64 ((readerSpan s).base + 8#64)).toNat = s.bytes.toList.length := by
  let ready := prelude s.cpu
  have ⟨sp, _, _, input, _⟩ := prelude_placement s.cpu
  have header : ready.readReg64 .x0 = s.inputHeader := input.trans entry.inputPointer
  have source : (inputHeaderRegion s).valid := entry.valid _ (by simp [immutableRegions])
  have apart : (frameRegion s).disjoint (inputHeaderRegion s) := entry.stackSeparate _ (by simp [immutableRegions])
  have oldOffset : ready.mem.read64 (s.inputHeader + 8#64) = s.cpu.mem.read64 (s.inputHeader + 8#64) :=
    prelude_changes.outside_word (other := inputHeaderRegion s) (frame_valid entry) source apart
      (offset := 8) (by change 16 ≤ 24; decide)
  have oldCount : ready.mem.read64 (s.inputHeader + 16#64) = s.cpu.mem.read64 (s.inputHeader + 16#64) :=
    prelude_changes.outside_word (other := inputHeaderRegion s) (frame_valid entry) source apart
      (offset := 16) (by change 24 ≤ 24; decide)
  have actual := local_span_layout ready
  change ready.sp = (frameRegion s).base at sp
  rw [sp, header, oldOffset, oldCount, entry.payload] at actual
  refine ⟨actual.1, ?_⟩
  have addr : (readerSpan s).base + 8#64 = (frameRegion s).base + 104#64 := by
    simp [readerSpan, BitVec.add_assoc]
  rw [addr]
  change ((makeSpan ready).mem.read64 ((frameRegion s).base + 104#64)).toNat = _
  rw [actual.2]
  rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
  exact entry.count

theorem reader_entry {s : Invocation} (entry : Entry s) :
    Snappy.ReadLength.ARM64.callEntry (readerStart s) := by
  have code : (readerRegion s).valid := entry.valid _ (by simp [immutableRegions])
  have input : s.input.valid := entry.valid _ (by simp [immutableRegions])
  have span : (readerSpan s).valid := slot_valid entry (offset := 96) (by decide)
  have result : (readerResult s).valid := slot_valid entry (offset := 112) (by decide)
  have apartCode : (readerResult s).disjoint (readerRegion s) :=
    slot_separate entry (offset := 112) (by decide) (entry.stackSeparate _ (by simp [immutableRegions]))
  have apartInput : (readerResult s).disjoint s.input :=
    slot_separate entry (offset := 112) (by decide) (entry.stackSeparate _ (by simp [immutableRegions]))
  have apartSpan : (readerResult s).disjoint (readerSpan s) := by
    refine Or.inr (Or.inr (Or.inr ?_))
    change ((frameRegion s).base + 96#64).toNat + 16 ≤ ((frameRegion s).base + 112#64).toNat
    rw [slot_nat entry (offset := 96) (by decide), slot_nat entry (offset := 112) (by decide)]
    omega
  have alignSpan : (readerSpan s).base.toNat % 8 = 0 :=
    slot_alignment entry (offset := 96) (by decide) (by decide)
  have alignResult : (readerResult s).base.toNat % 8 = 0 :=
    slot_alignment entry (offset := 112) (by decide) (by decide)
  have sp : (readerStart s).cpu.sp = (frameRegion s).base := (prelude_placement s.cpu).1
  have arg0 : (readerStart s).cpu.readReg64 .x0 = (readerSpan s).base := by
    change (prelude s.cpu).sp + 96#64 = _
    rw [(prelude_placement s.cpu).1]
    rfl
  have arg1 : (readerStart s).cpu.readReg64 .x1 = (readerResult s).base := by
    change (prelude s.cpu).sp + 112#64 = _
    rw [(prelude_placement s.cpu).1]
    rfl
  have lr : (readerStart s).cpu.readReg64 .lr = s.cpu.pc + 60#64 := rfl
  obtain ⟨spanBase, spanCount⟩ := constructs_reader_span entry
  have inputSize : s.bytes.toList.length ≤ s.input.size := by
    rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
    exact entry.countFits
  refine ⟨code, span, input, result, by change 16 ≤ 16; decide, inputSize,
    by change 16 ≤ 16; decide, apartCode,
    apartSpan, apartInput, alignSpan, alignResult, ?_, rfl, entry.running, ?_,
    reader_live_image entry, arg0, arg1, spanBase, spanCount, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sp]
    exact frame_alignment entry
  · rw [lr]
    exact no_reader_reentry s.cpu.pc
  · exact readerStart_changes.readable _ _ (entry.frameRead 96 (by decide))
  · change (readerStart s).cpu.mem.canRead ((frameRegion s).base + 96#64 + 8#64) 8 = true
    rw [BitVec.add_assoc, show 96#64 + 8#64 = 104#64 by rfl]
    exact readerStart_changes.readable _ _ (entry.frameRead 104 (by decide))
  · rw [readerStart_changes.canWrite]
    exact entry.frameWrite 112 (by decide)
  · change (readerStart s).cpu.mem.canWrite ((frameRegion s).base + 112#64 + 8#64) 8 = true
    rw [BitVec.add_assoc, show 112#64 + 8#64 = 120#64 by rfl, readerStart_changes.canWrite]
    exact entry.frameWrite 120 (by decide)
  · intro i byte nth
    change s.bytes.toList[i]? = some byte at nth
    have within : i < s.bytes.toList.length := by
      by_cases below : i < s.bytes.toList.length
      · exact below
      · rw [List.getElem?_eq_none (by omega)] at nth
        cases nth
    have valid : i < s.input.size := Nat.lt_of_lt_of_le within inputSize
    have cells := readerStart_changes.outside_region (other := s.input) (frame_valid entry) input
      (entry.stackSeparate _ (by simp [immutableRegions])) valid
    have read := entry.data i byte nth
    change (readerStart s).cpu.mem.canRead (s.input.base + BitVec.ofNat 64 i) 1 = true ∧
      (readerStart s).cpu.mem.read8 (s.input.base + BitVec.ofNat 64 i) = byte.toBitVec
    exact ⟨readerStart_changes.readable _ _ read.1, by simpa only [Memory.read8, cells] using read.2⟩

end Snappy.Uncompress.ARM64
