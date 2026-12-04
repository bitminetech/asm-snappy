import SnappyProofs.UncompressBlock.ARM64CopyElement
import SnappyProofs.UncompressBlock.ARM64CopyFieldGuard
import SnappyProofs.UncompressBlock.ARM64LongSetup
import SnappyProofs.UncompressBlock.ARM64SilentPrimitives

namespace Snappy.UncompressBlock.ARM64

open Arm64

def offsetField (initial : State) (consumed width : Nat) : Nat :=
  EthLib.Base.ByteOrder.ofLE (metadataSlice initial consumed width).toArray.toVector

def copyHeaderWords (initial : State) (consumed width : Nat) : List Address :=
  if consumed + width ≤ sourceSize initial then [BitVec.ofNat 64 (offsetField initial consumed width)]
  else []

def CopyHeaderResult (initial final : State) (consumed : Nat) (produced : ByteArray)
    (width high length : Nat) : Prop :=
  if consumed + width ≤ sourceSize initial then
    CopyResult initial final (consumed + width) produced (high + offsetField initial consumed width) length
  else
    CorruptResult initial final

private theorem address_nat (pointer : Address) (offset : Nat)
    (extent : pointer.toNat + offset < 2 ^ 64) :
    (pointer + BitVec.ofNat 64 offset).toNat = pointer.toNat + offset := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt extent]

private theorem metadata_byte {initial current : State}
    (entry : CallEntry initial) (outside : CellsUnchangedOutsideOutput initial current)
    (offset : Nat) (valid : offset < sourceSize initial) :
    offsetField initial offset 1 =
      (current.mem.read8 (sourceBase initial + BitVec.ofNat 64 offset)).toNat := by
  let bytes := sourceBytes initial
  have fits : offset < bytes.length := by simpa [bytes, sourceBytes] using valid
  have one : (bytes.drop offset).take 1 = [bytes[offset]'fits] := by
    have exactSize : ((bytes.drop offset).take 1).length = 1 := by simp; omega
    apply List.ext_getElem
    · simpa using exactSize
    · intro index next first
      have zero : index = 0 := by omega
      subst index
      simp [List.getElem_take, List.getElem_drop]
  change EthLib.Base.ByteOrder.ofLE ((bytes.drop offset).take 1).toArray.toVector = _
  have rewriteLength :=
    congrArg (fun field : List UInt8 => EthLib.Base.ByteOrder.ofLE field.toArray.toVector) one
  rw [rewriteLength, EthLib.Base.ByteOrder.ofLE_toVector, source_byte_preserved entry outside offset valid]
  simp [bytes, sourceBytes, List.getElem_map, List.getElem_range]

/-- Finish a type-one copy after dispatching from the tag. The offset byte is
read only after the actual extent guard succeeds. -/
theorem replay_one_byte_copy {initial current : State} {consumed : Nat} {produced : ByteArray}
    {tag : BitVec 8} (entry : CallEntry initial)
    (position : PayloadPosition initial current consumed produced)
    (pc : current.pc = initial.pc + 192#64)
    (tagWord : current.regs.regs 7#5 = tag.zeroExtend 64) :
    let length := 4 + (tag.toNat / 4) % 8
    let high := (tag.toNat / 32) * 256
    ∃ final steps trace, MetadataRun initial.pc steps trace (copyHeaderWords initial consumed 1) current final ∧
      steps ≤ 6 * length + 21 ∧ CopyHeaderResult initial final consumed produced 1 high length := by
  let width := CopyFieldWidth.one
  let checked := width.checked initial.pc current
  obtain ⟨guardTrace, guard⟩ := replay_copy_field_guard width position.running
    (loaded_outside_output entry position.outside) pc
  have guard := guard.silent position.running (by decide : 48 < 95) pc (by decide)
  have stablePosition : PayloadPosition initial checked consumed produced := position.relocate rfl rfl rfl
  have gap : (current.regs.regs 3#5).toNat ≤ (current.regs.regs 2#5).toNat ↔
      sourceSize initial ≤ consumed := by
    rw [position.sourceEnd, position.cursors.source, address_nat _ _ entry.sourceExtent,
      address_nat _ _ (by have := position.cursors.sourceWithin; have := entry.sourceExtent; omega)]
    omega
  by_cases fits : consumed + 1 ≤ sourceSize initial
  · have passed : width.refuses current = false := by
      change decide ((current.regs.regs 3#5).toNat ≤ (current.regs.regs 2#5).toNat) = false
      rw [decide_eq_false_iff_not, gap]
      omega
    have atField : checked.pc = initial.pc + 200#64 := by simp [checked, CopyFieldWidth.checked, passed, width, CopyFieldWidth.index]
    have readable : checked.mem.canRead (checked.regs.regs 2#5) 1 = true := by
      rw [stablePosition.cursors.source]
      exact source_range_readable entry stablePosition.outside fits
    obtain ⟨body, headerTrace, parsed, atBody, cursor, lengthWord, offsetWord, memory, running, unchanged⟩ :=
      replay_copy_one_field stablePosition.running (loaded_outside_output entry stablePosition.outside) atField readable
    have source : body.regs.regs 2#5 = sourceBase initial + BitVec.ofNat 64 (consumed + 1) := by
      rw [cursor, stablePosition.cursors.source, BitVec.ofNat_add, BitVec.add_assoc]
    have bodyPosition : PayloadPosition initial body (consumed + 1) produced :=
      stablePosition.readonlyAdvance fits source memory running (by
        intro index protectedRegister
        rcases protectedRegister with eq | eq | eq | eq <;> subst index <;>
          exact unchanged _ (by decide) (by decide) (by decide) (by decide))
    have len : copyLength body = 4 + (tag.toNat / 4) % 8 := by
      unfold copyLength
      rw [lengthWord, copy_one_length_nat checked tag tagWord]
    have off : copyOffset body = (tag.toNat / 32) * 256 + offsetField initial consumed 1 := by
      unfold copyOffset
      rw [offsetWord, copy_one_offset_nat checked tag tagWord, stablePosition.cursors.source,
        metadata_byte entry stablePosition.outside consumed (by omega)]
    have value : (checked.mem.read8 (checked.regs.regs 2#5)).zeroExtend 64 =
        BitVec.ofNat 64 (offsetField initial consumed 1) := by
      rw [stablePosition.cursors.source, metadata_byte entry stablePosition.outside consumed (by omega),
        BitVec.ofNat_toNat, BitVec.zeroExtend_eq_setWidth]
    rw [value] at parsed
    obtain ⟨final, bodySteps, bodyTrace, ran, bound, result⟩ :=
      replay_copy_body entry bodyPosition atBody off len
    refine ⟨final, 2 + 6 + bodySteps, (guardTrace ++ headerTrace) ++ bodyTrace, ?_, by omega, ?_⟩
    · simpa only [copyHeaderWords, ite_eq_left fits, List.nil_append, List.append_nil] using
        (guard.append parsed).append ran
    · rw [CopyHeaderResult, ite_eq_left fits]
      exact result
  · have refused : width.refuses current = true := by
      change decide ((current.regs.regs 3#5).toNat ≤ (current.regs.regs 2#5).toNat) = true
      rw [decide_eq_true_eq, gap]
      omega
    have atReturn : checked.pc = initial.pc + BitVec.ofNat 64 (4 * returnIndex false) := by
      simp [checked, CopyFieldWidth.checked, refused, width, returnIndex]
    obtain ⟨returnTrace, ran⟩ := replay_return_silent false stablePosition.running
      (loaded_outside_output entry stablePosition.outside) atReturn
    refine ⟨returnState checked false, 4, guardTrace ++ returnTrace, ?_, by omega, ?_⟩
    · rw [copyHeaderWords, ite_eq_right fits]
      exact guard.append ran
    · rw [CopyHeaderResult, ite_eq_right fits]
      exact ⟨rfl, rfl, stablePosition.outside, stablePosition.permissions, stablePosition.running⟩

def CopyOffsetWidth.fieldGuard : CopyOffsetWidth → CopyFieldWidth
  | .two => .two
  | .four => .four

private theorem wide_guard_refuses (width : CopyOffsetWidth) (state : State) :
    width.fieldGuard.refuses state = decide ((state.regs.regs 11#5).toNat < width.size.bytes) := by
  cases width <;> rfl

private theorem wide_guard_success (width : CopyOffsetWidth) (base : Address) (state : State)
    (enough : width.fieldGuard.refuses state = false) :
    (width.fieldGuard.checked base state).pc = base + BitVec.ofNat 64 (4 * width.index) := by
  cases width <;> simp only [CopyOffsetWidth.fieldGuard] at enough <;>
    simp [CopyFieldWidth.checked, enough, CopyOffsetWidth.fieldGuard,
      CopyFieldWidth.index, CopyOffsetWidth.index]

private theorem field_bytes_eq {initial current : State} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (position : PayloadPosition initial current consumed produced)
    (width : CopyOffsetWidth) (enough : consumed + width.size.bytes ≤ sourceSize initial) :
    width.fieldBytes current = metadataSlice initial consumed width.size.bytes := by
  have size : (metadataSlice initial consumed width.size.bytes).length = width.size.bytes := by
    simp only [metadataSlice, sourceBytes, List.length_take, List.length_drop, List.length_map, List.length_range]
    omega
  apply List.ext_getElem
  · simpa [CopyOffsetWidth.fieldBytes] using size.symm
  · intro index left right
    have available : index < width.size.bytes := by simpa [CopyOffsetWidth.fieldBytes] using left
    have valid : consumed + index < sourceSize initial := by omega
    simp only [CopyOffsetWidth.fieldBytes, metadataSlice, sourceBytes, List.getElem_map,
      List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [position.cursors.source, BitVec.add_assoc, ← BitVec.ofNat_add,
      source_byte_preserved entry position.outside _ valid]

/-- Once the two- or four-byte format is selected, the real guard either
returns corruption or loads the exact offset and enters the copy body. -/
theorem replay_wide_copy_header {initial current : State} {consumed length : Nat}
    {produced : ByteArray} (entry : CallEntry initial)
    (position : PayloadPosition initial current consumed produced)
    (width : CopyOffsetWidth)
    (pc : current.pc = initial.pc + BitVec.ofNat 64 (4 * width.fieldGuard.index))
    (available : (current.regs.regs 11#5).toNat = sourceSize initial - consumed)
    (lengthWord : copyLength current = length) :
    ∃ final steps trace, MetadataRun initial.pc steps trace (copyHeaderWords initial consumed width.size.bytes) current final ∧
      steps ≤ 6 * length + 17 ∧ CopyHeaderResult initial final consumed produced width.size.bytes 0 length := by
  let checked := width.fieldGuard.checked initial.pc current
  obtain ⟨guardTrace, guard⟩ := replay_copy_field_guard width.fieldGuard position.running
    (loaded_outside_output entry position.outside) pc
  have guard := guard.silent (show checked.status = .Running by cases width <;> exact position.running)
    (by cases width <;> decide) pc (by cases width <;> decide)
  have registers : checked.regs = current.regs := by cases width <;> rfl
  have memory : checked.mem = current.mem := by cases width <;> rfl
  have status : checked.status = current.status := by cases width <;> rfl
  have checkedPosition := position.relocate registers memory status
  by_cases fits : consumed + width.size.bytes ≤ sourceSize initial
  · have passed : width.fieldGuard.refuses current = false := by
      rw [wide_guard_refuses, available, decide_eq_false_iff_not]
      omega
    have atField := wide_guard_success width initial.pc current passed
    have readable : checked.mem.canRead (checked.regs.regs 2#5) width.size.bytes = true := by
      rw [checkedPosition.cursors.source]
      exact source_range_readable entry checkedPosition.outside fits
    obtain ⟨fieldSteps, fieldTrace, field, fieldBound⟩ := replay_copy_wide_field width
      checkedPosition.running (loaded_outside_output entry checkedPosition.outside) atField readable
    let body := width.after initial.pc checked
    have bodyPC : body.pc = initial.pc + 272#64 := by cases width <;> rfl
    have cursor : body.regs.regs 2#5 = checked.regs.regs 2#5 + BitVec.ofNat 64 width.size.bytes := by
      cases width <;> rfl
    have source : body.regs.regs 2#5 = sourceBase initial + BitVec.ofNat 64 (consumed + width.size.bytes) := by
      rw [cursor, checkedPosition.cursors.source, BitVec.ofNat_add, BitVec.add_assoc]
    have sameMem : body.mem = checked.mem := by cases width <;> rfl
    have running : body.status = .Running := by cases width <;> exact checkedPosition.running
    have bodyPosition := checkedPosition.readonlyAdvance fits source sameMem running (by
      intro index coordinate
      rcases coordinate with h | h | h | h <;> subst index <;> cases width <;> rfl)
    have length : copyLength body = length := by
      have stable : copyLength body = copyLength checked := by cases width <;> rfl
      rw [stable]
      simpa only [copyLength, registers] using lengthWord
    have offset : copyOffset body = 0 + offsetField initial consumed width.size.bytes := by
      unfold copyOffset
      change ((width.after initial.pc checked).regs.regs 10#5).toNat = _
      rw [wide_copy_offset_nat width checked initial.pc, field_bytes_eq entry checkedPosition width fits]
      simp [offsetField]
    have raw : checked.mem.readSized width.size false (checked.regs.regs 2#5) =
        body.regs.regs 10#5 := by cases width <;> rfl
    have word : body.regs.regs 10#5 = BitVec.ofNat 64 (offsetField initial consumed width.size.bytes) := by
      have exactOffset : (body.regs.regs 10#5).toNat = offsetField initial consumed width.size.bytes := by
        simpa only [copyOffset, Nat.zero_add] using offset
      rw [← exactOffset, BitVec.ofNat_toNat]
      rfl
    rw [raw, word] at field
    obtain ⟨final, bodySteps, bodyTrace, executed, bound, post⟩ :=
      replay_copy_body entry bodyPosition bodyPC offset length
    refine ⟨final, (2 + fieldSteps) + bodySteps, (guardTrace ++ fieldTrace) ++ bodyTrace, ?_, by omega, ?_⟩
    · simpa only [copyHeaderWords, ite_eq_left fits, List.nil_append, List.append_nil] using
        (guard.append field).append executed
    · rw [CopyHeaderResult, ite_eq_left fits]
      exact post
  · have refused : width.fieldGuard.refuses current = true := by
      rw [wide_guard_refuses, available, decide_eq_true_eq]
      have := position.cursors.sourceWithin
      omega
    have atReturn : checked.pc = initial.pc + BitVec.ofNat 64 (4 * returnIndex false) := by
      simp [checked, CopyFieldWidth.checked, refused, returnIndex]
    obtain ⟨returnTrace, ran⟩ := replay_return_silent false checkedPosition.running
      (loaded_outside_output entry checkedPosition.outside) atReturn
    refine ⟨returnState checked false, 4, guardTrace ++ returnTrace, ?_, by omega, ?_⟩
    · rw [copyHeaderWords, ite_eq_right fits]
      exact guard.append ran
    · rw [CopyHeaderResult, ite_eq_right fits]
      exact ⟨rfl, rfl, checkedPosition.outside, checkedPosition.permissions, checkedPosition.running⟩

def copyFieldBytes (tag : BitVec 8) : Nat :=
  if tag.toNat % 4 = 1 then 1 else if tag.toNat % 4 = 2 then 2 else 4

def copyTagLength (tag : BitVec 8) : Nat :=
  if tag.toNat % 4 = 1 then 4 + (tag.toNat / 4) % 8 else tag.toNat / 4 + 1

def copyTagOffsetHigh (tag : BitVec 8) : Nat :=
  if tag.toNat % 4 = 1 then (tag.toNat / 32) * 256 else 0

private theorem wide_copy_length {state : State} {tag : BitVec 8}
    (word : state.regs.regs 7#5 = tag.zeroExtend 64) :
    (wideCopyLengthBits state).toNat = tag.toNat / 4 + 1 := by
  have noWrap : tag.toNat / 4 + 1 < 2 ^ 64 := by have := tag.isLt; omega
  simp only [wideCopyLengthBits, word, BitVec.toNat_add, BitVec.toNat_ushiftRight,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  change ((tag.toNat % 2 ^ 64 / 4 + 1) % 2 ^ 64) = _
  rw [Nat.mod_eq_of_lt (show tag.toNat < 2 ^ 64 by have := tag.isLt; omega), Nat.mod_eq_of_lt noWrap]

/-- Compose the complete live copy operation, including the type dispatch,
offset width and little-endian value, validation, and overlapping copy. -/
theorem replay_copy_element {initial current : State} {consumed : Nat}
    {produced : ByteArray} {tag : BitVec 8} (entry : CallEntry initial)
    (position : PayloadPosition initial current consumed produced)
    (pc : current.pc = initial.pc + 184#64)
    (tagWord : current.regs.regs 7#5 = tag.zeroExtend 64)
    (kind : (current.regs.regs 8#5).toNat = tag.toNat % 4) :
    ∃ final steps trace, MetadataRun initial.pc steps trace
      (copyHeaderWords initial consumed (copyFieldBytes tag)) current final ∧
      steps ≤ 6 * copyTagLength tag + 24 ∧
      CopyHeaderResult initial final consumed produced (copyFieldBytes tag)
        (copyTagOffsetHigh tag) (copyTagLength tag) := by
  obtain ⟨dispatchTrace, dispatch⟩ := replay_copy_tag_dispatch position.running
    (loaded_outside_output entry position.outside) pc
  have dispatch := dispatch.silent position.running (by decide : 46 < 95) pc (by decide)
  let selected := copyTagDispatched initial.pc current
  have registers : selected.regs = current.regs := rfl
  have selectedPosition := position.relocate (next := selected) registers rfl rfl
  have low32 : ((current.regs.regs 8#5).truncate 32).toNat = tag.toNat % 4 := by
    simp [BitVec.toNat_setWidth, kind, Nat.mod_eq_of_lt (show tag.toNat % 4 < 2 ^ 32 by omega)]
  have comparisons (n : Nat) (small : n < 2 ^ 32) :
      (current.regs.regs 8#5).truncate 32 = BitVec.ofNat 32 n ↔ tag.toNat % 4 = n := by
    rw [← BitVec.toNat_inj, low32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have selectsOne : (current.regs.regs 8#5).truncate 32 = 1#32 ↔ tag.toNat % 4 = 1 :=
    comparisons 1 (by decide)
  have selectsTwo : (current.regs.regs 8#5).truncate 32 = 2#32 ↔ tag.toNat % 4 = 2 :=
    comparisons 2 (by decide)
  by_cases one : tag.toNat % 4 = 1
  · have selectedPC : selected.pc = initial.pc + 192#64 := by
      simp [selected, copyTagDispatched, selectsOne.mpr one]
    obtain ⟨final, copySteps, copyTrace, ran, bound, post⟩ :=
      replay_one_byte_copy entry selectedPosition selectedPC (registers.symm ▸ tagWord)
    refine ⟨final, 2 + copySteps, dispatchTrace ++ copyTrace, ?_, ?_, ?_⟩
    · simpa only [copyFieldBytes, ite_eq_left one, List.nil_append] using dispatch.append ran
    · simp only [copyTagLength, ite_eq_left one]
      omega
    · simpa only [copyTagLength, copyTagOffsetHigh, copyFieldBytes, ite_eq_left one] using post
  · have selectedPC : selected.pc = initial.pc + 224#64 := by
      unfold selected copyTagDispatched
      rw [ite_eq_right (fun eq => one (selectsOne.mp eq))]
    obtain ⟨header, widthTrace, widthPath, target, word, room, memory, running, stable⟩ :=
      replay_copy_wide_dispatch selectedPosition.running
        (loaded_outside_output entry selectedPosition.outside) selectedPC
    have widthPath := widthPath.silent running (by decide : 56 < 95) selectedPC (by decide)
    have source : header.regs.regs 2#5 = sourceBase initial + BitVec.ofNat 64 consumed := by
      rw [stable 2#5 (by decide) (by decide)]
      exact selectedPosition.cursors.source
    have headerPosition := selectedPosition.readonlyAdvance position.cursors.sourceWithin source memory running (by
      intro index coordinate
      rcases coordinate with h | h | h | h <;> subst index <;> exact stable _ (by decide) (by decide))
    have length : copyLength header = tag.toNat / 4 + 1 := by
      unfold copyLength
      rw [word, wide_copy_length (registers.symm ▸ tagWord)]
    have available : (header.regs.regs 11#5).toNat = sourceSize initial - consumed := by
      rw [room, selectedPosition.sourceEnd, selectedPosition.cursors.source]
      exact span_distance _ position.cursors.sourceWithin (by have := entry.sourceExtent; omega)
    have selectedKind : (selected.regs.regs 8#5).truncate 32 = 2#32 ↔ tag.toNat % 4 = 2 := by
      rw [registers]
      exact selectsTwo
    by_cases two : tag.toNat % 4 = 2
    · have headerPC : header.pc = initial.pc + BitVec.ofNat 64 (4 * CopyOffsetWidth.two.fieldGuard.index) := by
        rw [target, ite_eq_left (selectedKind.mpr two)]
        rfl
      obtain ⟨final, copySteps, copyTrace, ran, bound, post⟩ :=
        replay_wide_copy_header entry headerPosition .two headerPC available length
      refine ⟨final, 2 + 5 + copySteps, (dispatchTrace ++ widthTrace) ++ copyTrace, ?_, ?_, ?_⟩
      · change MetadataRun initial.pc copySteps copyTrace (copyHeaderWords initial consumed 2) header final at ran
        simpa only [copyFieldBytes, ite_eq_right one, ite_eq_left two, List.nil_append] using
          (dispatch.append widthPath).append ran
      · simp only [copyTagLength, ite_eq_right one]
        omega
      · change CopyHeaderResult initial final consumed produced 2 0 (tag.toNat / 4 + 1) at post
        simpa only [copyTagLength, copyTagOffsetHigh, copyFieldBytes, ite_eq_right one, ite_eq_left two] using post
    · have headerPC : header.pc = initial.pc + BitVec.ofNat 64 (4 * CopyOffsetWidth.four.fieldGuard.index) := by
        rw [target, ite_eq_right (fun eq => two (selectedKind.mp eq))]
        rfl
      obtain ⟨final, copySteps, copyTrace, ran, bound, post⟩ :=
        replay_wide_copy_header entry headerPosition .four headerPC available length
      refine ⟨final, 2 + 5 + copySteps, (dispatchTrace ++ widthTrace) ++ copyTrace, ?_, ?_, ?_⟩
      · change MetadataRun initial.pc copySteps copyTrace (copyHeaderWords initial consumed 4) header final at ran
        simpa only [copyFieldBytes, ite_eq_right one, ite_eq_right two, List.nil_append] using
          (dispatch.append widthPath).append ran
      · simp only [copyTagLength, ite_eq_right one]
        omega
      · change CopyHeaderResult initial final consumed produced 4 0 (tag.toNat / 4 + 1) at post
        simpa only [copyTagLength, copyTagOffsetHigh, copyFieldBytes, ite_eq_right one, ite_eq_right two] using post

end Snappy.UncompressBlock.ARM64
