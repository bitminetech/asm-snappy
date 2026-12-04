import SnappyProofs.UncompressBlock.X86_64CopyValidate
import SnappyProofs.UncompressBlock.X86_64CopyTagOne
import SnappyProofs.UncompressBlock.X86_64CopyTagWide
import SnappyProofs.UncompressBlock.X86_64FieldValue

namespace Snappy.UncompressBlock.X86_64

open X86
open EthLib.Networking.Snappy

private theorem replay_copy_ready {initial : CallState} {current : Cpu} {consumed width : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (position : Position initial.cpu current (consumed + width) produced)
    (pc : current.rip = initial.cpu.rip + 280#64) :
    ∃ final trace, trace.length ≤ 8 * copyLength current + 18 ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧
      metadataTrace initial.cpu trace = [] ∧
      ElementOutcome initial.cpu final consumed
      (relativeCopy (outputSize initial.cpu) produced width (copyOffset current) (copyLength current)) := by
  by_cases fits : 0 < copyOffset current ∧ copyOffset current ≤ produced.size ∧
      produced.size + copyLength current ≤ outputSize initial.cpu
  · obtain ⟨final, trace, decoded, bound, replay, scope, metadata, copied, result⟩ :=
      replay_copy_payload entry position pc fits.1 fits.2.1 fits.2.2
    exact ⟨final, trace, bound, replay, scope, metadata, by simpa [relativeCopy, fits, copied, Except.toOption, ElementOutcome] using result⟩
  · have over : copyOffset current = 0 ∨ produced.size < copyOffset current ∨
        outputSize initial.cpu < produced.size + copyLength current := by omega
    obtain ⟨final, trace, bound, replay, free, checked, _, _, refused⟩ := replay_copy_validation entry position pc
    refine ⟨final, trace, by omega, replay, free.scopedReads _, free.metadata_none _, ?_⟩
    simp only [relativeCopy, fits, ite_false, ElementOutcome]
    exact ⟨by simpa [over] using refused, checked.running, checked.outside, checked.stack⟩

private theorem after_copy_one_bytes {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (position : Position initial.cpu current consumed produced)
    (pc : current.rip = initial.cpu.rip + 208#64) {tag : UInt8}
    (tagged : current.regs.rax = tag.toBitVec.zeroExtend 64)
    (available : consumed < sourceSize initial.cpu) :
    ∃ final trace, trace.length ≤ 116 ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧
      metadataTrace initial.cpu trace = [fieldValue ((sourceBytes initial.cpu).drop consumed) 1] ∧
      ElementOutcome initial.cpu final consumed (relativeCopy (outputSize initial.cpu) produced 1
        (tag.toNat / 32 * 256 + fieldValue ((sourceBytes initial.cpu).drop consumed) 1)
        (4 + (tag.toNat / 4) % 8)) := by
  have readable : SourceByte initial.cpu current.regs.rdx := ⟨consumed, available, position.sourceCursor⟩
  obtain ⟨prepared, first, firstLen, replay, firstScope, firstMetadata, ready, lengthVal, offsetVal, source,
    sourceEnd, outputStart, outputEnd, output, stack, memory, live⟩ :=
    replay_copy_one_field entry (position.image entry) position.running pc tagged readable
  have nextSource : prepared.regs.rdx = sourceBase initial.cpu + BitVec.ofNat 64 (consumed + 1) := by
    rw [source, position.sourceCursor, BitVec.ofNat_add, BitVec.add_assoc]
  have preparedPosition : Position initial.cpu prepared (consumed + 1) produced := by
    refine ⟨rfl, live, by omega, position.outputWithin, nextSource, sourceEnd.trans position.sourceEnd,
      outputStart.trans position.outputStart, outputEnd.trans position.outputEnd,
      output.trans position.outputCursor, ?_, ?_, stack.trans position.stack, position.initialized.relocate memory⟩
    · intro index inside
      change prepared.mem.read _ = _
      rw [memory]
      exact position.outputPrefix index inside
    · exact position.outside.relocate memory
  obtain ⟨final, rest, bound, ran, restScope, restMetadata, outcome⟩ := replay_copy_ready entry preparedPosition ready
  have len : copyLength prepared = 4 + (tag.toNat / 4) % 8 := by
    unfold copyLength
    rw [lengthVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  have byte := source_field_value entry position.outside (consumed := consumed) (width := 1) (by omega) (by decide)
  have byteValue : (current.mem.read current.regs.rdx).toNat = fieldValue ((sourceBytes initial.cpu).drop consumed) 1 := by
    rw [position.sourceCursor]
    simpa [Mem.readN, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
      have := (current.mem.read (sourceBase initial.cpu + BitVec.ofNat 64 consumed)).isLt
      omega : (current.mem.read (sourceBase initial.cpu + BitVec.ofNat 64 consumed)).toNat < 2 ^ 64)] using byte
  have off : copyOffset prepared = tag.toNat / 32 * 256 + fieldValue ((sourceBytes initial.cpu).drop consumed) 1 := by
    have tagSize := tag.toBitVec.isLt
    have byteSize := (current.mem.read current.regs.rdx).isLt
    unfold copyOffset
    rw [offsetVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), byteValue]
    rfl
  rw [len, off] at outcome
  exact ⟨final, first ++ rest, by
    rw [List.length_append, firstLen]
    rw [len] at bound
    have cap := Nat.mod_lt (tag.toNat / 4) (by decide : 0 < 8)
    omega, replay.append ran,
    scopes_append position.outside replay (firstScope _) restScope, by
      rw [metadataTrace_append, firstMetadata, restMetadata, List.append_nil, position.sourceCursor]
      exact congrArg (fun number => [number])
        (source_field_value entry (CellsUnchangedOutsideOutput.of_memory (initial := initial.cpu) rfl)
          (by omega) (by decide)), outcome⟩

theorem replay_copy_one_body {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (position : Position initial.cpu current consumed produced) (tag : UInt8)
    (pc : current.rip = initial.cpu.rip + 199#64) (tagged : current.regs.rax = tag.toBitVec.zeroExtend 64) :
    ∃ final trace, trace.length ≤ 118 ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧
      metadataTrace initial.cpu trace =
        (if 1 ≤ ((sourceBytes initial.cpu).drop consumed).length then
          [fieldValue ((sourceBytes initial.cpu).drop consumed) 1] else []) ∧
      ElementOutcome initial.cpu final consumed
      (if 1 ≤ ((sourceBytes initial.cpu).drop consumed).length then
        relativeCopy (outputSize initial.cpu) produced 1
          (tag.toNat / 32 * 256 + fieldValue ((sourceBytes initial.cpu).drop consumed) 1) (4 + (tag.toNat / 4) % 8)
      else none) := by
  obtain ⟨checked, first, firstLen, ran, firstFree, choice, regs, mem, live⟩ := replay_copy_one_guard entry position pc
  have guarded : Position initial.cpu checked consumed produced := by
    apply position.relocate mem live <;> rw [regs]
  have size : ((sourceBytes initial.cpu).drop consumed).length = sourceSize initial.cpu - consumed := by
    simp [sourceBytes, List.length_drop]
  by_cases available : consumed < sourceSize initial.cpu
  · have fits : 1 ≤ ((sourceBytes initial.cpu).drop consumed).length := by rw [size]; omega
    rw [ite_eq_left available] at choice
    have sameTag : checked.regs.rax = tag.toBitVec.zeroExtend 64 := by rw [regs]; exact tagged
    obtain ⟨final, rest, bound, executed, restScope, restMetadata, outcome⟩ := after_copy_one_bytes entry guarded choice sameTag available
    exact ⟨final, first ++ rest, by rw [List.length_append]; omega, ran.append executed,
      scopes_append position.outside ran (firstFree.scopedReads _) restScope,
      by simp only [metadataTrace_append, firstFree.metadata_none, restMetadata, fits, ite_true, List.nil_append], by rw [ite_eq_left fits]; exact outcome⟩
  · have refused : ¬ 1 ≤ ((sourceBytes initial.cpu).drop consumed).length := by rw [size]; omega
    rw [ite_eq_right available] at choice
    refine ⟨checked, first, by omega, ran, firstFree.scopedReads _, by simp only [firstFree.metadata_none, refused, ite_false], ?_⟩
    rw [ite_eq_right refused]
    exact ⟨choice, live, guarded.outside, guarded.stack⟩

private theorem finish_wide_copy_field {initial : CallState} {current : Cpu} {consumed : Nat}
    {produced : ByteArray} (entry : CallEntry initial) (width : WideCopyField)
    (position : Position initial.cpu current consumed produced)
    (pc : current.rip = initial.cpu.rip + BitVec.ofNat 64 (width.loadedPC + 4)) :
    ∃ final trace, trace.length ≤ 1 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧ final.rip = initial.cpu.rip + 280#64 ∧
      final.regs = current.regs ∧ final.mem = current.mem ∧ final.ms = none := by
  cases width
  · obtain ⟨final, trace, count, ran, free, effect⟩ :=
      replay_short_copy_finish entry (position.image entry) position.running pc
    exact ⟨final, trace, by omega, ran, free, by rw [effect], by rw [effect], by rw [effect], by rw [effect]; exact position.running⟩
  · exact ⟨current, [], by decide, .done _, ReadFree.nil, pc, rfl, rfl, position.running⟩

theorem replay_wide_body {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (position : Position initial.cpu current consumed produced) (width : WideCopyField)
    (pc : current.rip = initial.cpu.rip + BitVec.ofNat 64 width.checkPC)
    (availableWord : current.regs.rsi.toNat = sourceSize initial.cpu - consumed) :
    ∃ final trace, trace.length ≤ 8 * copyLength current + 23 ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧
      metadataTrace initial.cpu trace =
        (if width.size.bytes ≤ ((sourceBytes initial.cpu).drop consumed).length then
          [fieldValue ((sourceBytes initial.cpu).drop consumed) width.size.bytes] else []) ∧
      ElementOutcome initial.cpu final consumed
      (if width.size.bytes ≤ ((sourceBytes initial.cpu).drop consumed).length then
        relativeCopy (outputSize initial.cpu) produced width.size.bytes
          (fieldValue ((sourceBytes initial.cpu).drop consumed) width.size.bytes) (copyLength current)
      else none) := by
  obtain ⟨checked, first, firstLen, checkedRange, firstFree, nextPC, sameRegs, sameMem, checkedLive⟩ :=
    replay_wide_copy_guard width entry (position.image entry) position.running pc
  have checkedPosition : Position initial.cpu checked consumed produced := by
    apply position.relocate sameMem checkedLive <;> rw [sameRegs]
  have within := position.sourceWithin
  have size : ((sourceBytes initial.cpu).drop consumed).length = sourceSize initial.cpu - consumed := by
    simp [sourceBytes, List.length_drop]
  rw [availableWord] at nextPC
  by_cases available : consumed + width.size.bytes ≤ sourceSize initial.cpu
  · have fits : width.size.bytes ≤ ((sourceBytes initial.cpu).drop consumed).length := by rw [size]; omega
    have notShort : ¬ sourceSize initial.cpu - consumed < width.size.bytes := by omega
    rw [ite_eq_right notShort] at nextPC
    have readAllowed (lane : Nat) (inside : lane < width.size.bytes) :
        SourceByte initial.cpu (checked.regs.rdx + BitVec.ofNat 64 lane) := by
      rw [checkedPosition.sourceCursor, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ⟨consumed + lane, by omega, rfl⟩
    obtain ⟨parsed, second, secondLen, fieldRead, fieldScope, fieldMetadata, fieldNext, regs, memory, live⟩ :=
      replay_wide_copy_field width (initial := initial) (checkedPosition.image entry) checkedLive nextPC readAllowed
    have parsedSource : parsed.regs.rdx = sourceBase initial.cpu + BitVec.ofNat 64 (consumed + width.size.bytes) := by
      rw [regs]
      change checked.regs.rdx + BitVec.ofNat 64 width.size.bytes = _
      rw [checkedPosition.sourceCursor, BitVec.ofNat_add, BitVec.add_assoc]
    have parsedPosition : Position initial.cpu parsed (consumed + width.size.bytes) produced := by
      refine ⟨rfl, live, available, position.outputWithin, parsedSource, ?_, ?_, ?_, ?_, ?_, ?_, ?_, checkedPosition.initialized.relocate memory⟩
      · rw [regs]; exact checkedPosition.sourceEnd
      · rw [regs]; exact checkedPosition.outputStart
      · rw [regs]; exact checkedPosition.outputEnd
      · rw [regs]; exact checkedPosition.outputCursor
      · intro index inside
        change parsed.mem.read _ = _
        rw [memory]
        exact checkedPosition.outputPrefix index inside
      · exact checkedPosition.outside.relocate memory
      · rw [regs]; exact checkedPosition.stack
    obtain ⟨prepared, third, thirdBound, finished, thirdFree, readyPC, readyRegs, readyMem, readyLive⟩ :=
      finish_wide_copy_field entry width parsedPosition fieldNext
    have preparedPosition : Position initial.cpu prepared (consumed + width.size.bytes) produced := by
      apply parsedPosition.relocate readyMem readyLive <;> rw [readyRegs]
    have offset : copyOffset prepared = fieldValue ((sourceBytes initial.cpu).drop consumed) width.size.bytes := by
      unfold copyOffset
      rw [readyRegs, regs]
      change (checked.mem.readN checked.regs.rdx width.size.bytes).toNat = _
      rw [checkedPosition.sourceCursor]
      exact source_field_value entry checkedPosition.outside available (by cases width <;> decide)
    have len : copyLength prepared = copyLength current := by
      unfold copyLength
      rw [readyRegs, regs, sameRegs]
      rfl
    obtain ⟨final, rest, restBound, replay, restScope, restMetadata, outcome⟩ := replay_copy_ready entry preparedPosition readyPC
    rw [offset, len] at outcome
    rw [len] at restBound
    have fieldData : metadataTrace initial.cpu second =
        [fieldValue ((sourceBytes initial.cpu).drop consumed) width.size.bytes] := by
      rw [fieldMetadata, checkedPosition.sourceCursor]
      exact congrArg (fun number => [number])
        (source_field_value entry (CellsUnchangedOutsideOutput.of_memory (initial := initial.cpu) rfl)
          available (by cases width <;> decide))
    have headers := (checkedRange.append fieldRead).append finished
    have scope := ScopedReads.append_any (ScopedReads.append_any firstFree.scopedReads fieldScope) thirdFree.scopedReads
    exact ⟨final, first ++ second ++ third ++ rest, by simp only [List.length_append]; omega,
      headers.append replay, scopes_append position.outside headers (scope _) restScope,
      by simp only [metadataTrace_append, firstFree.metadata_none, fieldData, thirdFree.metadata_none,
        restMetadata, fits, ite_true, List.nil_append, List.append_nil],
      by rw [ite_eq_left fits]; exact outcome⟩
  · have tooShort : sourceSize initial.cpu - consumed < width.size.bytes := by omega
    have refuses : ¬ width.size.bytes ≤ ((sourceBytes initial.cpu).drop consumed).length := by rw [size]; omega
    rw [ite_eq_left tooShort] at nextPC
    refine ⟨checked, first, by omega, checkedRange, firstFree.scopedReads _, by simp only [firstFree.metadata_none, refuses, ite_false], ?_⟩
    rw [ite_eq_right refuses]
    exact ⟨nextPC, checkedLive, checkedPosition.outside, checkedPosition.stack⟩


private theorem observed_copy_fields (declared produced : Nat) (tag : UInt8)
    (rest : List UInt8) (isCopy : tag.toNat % 4 ≠ 0) :
    (observeHeader declared produced tag rest).fields =
      if copyWidth tag.toNat ≤ rest.length then [fieldValue rest (copyWidth tag.toNat)] else [] := by
  simp only [observeHeader, isCopy, ite_false]
  split <;> rfl

theorem replay_copy_element {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (position : Position initial.cpu current consumed produced)
    (tag : UInt8) (isCopy : tag.toNat % 4 ≠ 0) (atCopy : current.rip = initial.cpu.rip + 189#64)
    (value : current.regs.rax = tag.toBitVec.zeroExtend 64) :
    ∃ final trace, trace.length ≤ 550 ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧
      metadataTrace initial.cpu trace =
        (observeHeader (outputSize initial.cpu) produced.size tag ((sourceBytes initial.cpu).drop consumed)).fields ∧
      ElementOutcome initial.cpu final consumed
      (relativeElement (outputSize initial.cpu) tag ((sourceBytes initial.cpu).drop consumed) produced) := by
  obtain ⟨header, first, firstLen, dispatched, firstFree, pc, regs, mem, live⟩ :=
    replay_copy_dispatch entry (position.image entry) position.running atCopy value
  have next : Position initial.cpu header consumed produced := by
    apply position.relocate mem live <;> rw [regs] <;> rfl
  have tagNat : tag.toBitVec.toNat = tag.toNat := rfl
  rw [tagNat] at pc regs
  have tagWord : header.regs.rax = tag.toBitVec.zeroExtend 64 := by rw [regs]; exact value
  by_cases one : tag.toNat % 4 = 1
  · have atOne : header.rip = initial.cpu.rip + 199#64 := by simpa [one] using pc
    obtain ⟨final, rest, tailBound, replay, restScope, restMetadata, outcome⟩ := replay_copy_one_body entry next tag atOne tagWord
    exact ⟨final, first ++ rest, by rw [List.length_append]; omega, dispatched.append replay,
      scopes_append position.outside dispatched (firstFree.scopedReads _) restScope,
      by simpa [metadataTrace_append, firstFree.metadata_none, observed_copy_fields _ _ _ _ isCopy, copyWidth, one] using restMetadata, by
      simpa [relativeElement, copyWidth, copyTagLen, copyTagHigh, isCopy, one] using outcome⟩
  · have atWide : header.rip = initial.cpu.rip + 235#64 := by simpa [one] using pc
    have kindWord : header.regs.rcx = BitVec.ofNat 64 (tag.toNat % 4) := by rw [regs]; rfl
    have wide : tag.toNat % 4 = 2 ∨ tag.toNat % 4 = 3 := by omega
    obtain ⟨parsed, second, secondLen, wideTrace, secondFree, widePC, lengthVal, availableVal, cursor, inputEnd,
      outputStart, outputEnd, outputCursor, stack, wideMem, wideLive⟩ :=
      replay_copy_wide_dispatch entry (next.image entry) live atWide tagWord kindWord (by simpa only [tagNat] using wide)
    rw [tagNat] at widePC lengthVal
    have parsedPosition := next.relocate wideMem wideLive cursor inputEnd outputStart outputEnd outputCursor stack
    have available : parsed.regs.rsi.toNat = sourceSize initial.cpu - consumed := by
      rw [availableVal, next.sourceEnd, next.sourceCursor]
      exact span_distance _ next.sourceWithin (by have := entry.sourceEnd; omega)
    have len : copyLength parsed = tag.toNat / 4 + 1 := by
      unfold copyLength
      rw [lengthVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := tag.toBitVec.isLt; omega)]
    by_cases two : tag.toNat % 4 = 2
    · have atField : parsed.rip = initial.cpu.rip + BitVec.ofNat 64 WideCopyField.short.checkPC := by
        simpa only [two, ite_true, WideCopyField.checkPC] using widePC
      obtain ⟨final, third, thirdBound, replay, restScope, restMetadata, outcome⟩ := replay_wide_body entry parsedPosition .short atField available
      rw [len] at outcome thirdBound
      exact ⟨final, first ++ second ++ third, by simp only [List.length_append]; have := tag.toBitVec.isLt; omega, (dispatched.append wideTrace).append replay,
        scopes_append position.outside (dispatched.append wideTrace) ((firstFree.append secondFree).scopedReads _) restScope,
        by simpa [metadataTrace_append, firstFree.metadata_none, secondFree.metadata_none, observed_copy_fields _ _ _ _ isCopy,
          copyWidth, one, two, WideCopyField.size, Size.bytes] using restMetadata, by
        simpa [relativeElement, copyWidth, copyTagLen, copyTagHigh, isCopy, one, two,
          WideCopyField.size, Size.bytes] using outcome⟩
    · have atField : parsed.rip = initial.cpu.rip + BitVec.ofNat 64 WideCopyField.long.checkPC := by
        simpa only [two, ite_false, WideCopyField.checkPC] using widePC
      obtain ⟨final, third, thirdBound, replay, restScope, restMetadata, outcome⟩ := replay_wide_body entry parsedPosition .long atField available
      rw [len] at outcome thirdBound
      exact ⟨final, first ++ second ++ third, by simp only [List.length_append]; have := tag.toBitVec.isLt; omega, (dispatched.append wideTrace).append replay,
        scopes_append position.outside (dispatched.append wideTrace) ((firstFree.append secondFree).scopedReads _) restScope,
        by simpa [metadataTrace_append, firstFree.metadata_none, secondFree.metadata_none, observed_copy_fields _ _ _ _ isCopy,
          copyWidth, one, two, WideCopyField.size, Size.bytes] using restMetadata, by
        simpa [relativeElement, copyWidth, copyTagLen, copyTagHigh, isCopy, one, two,
          WideCopyField.size, Size.bytes] using outcome⟩


end Snappy.UncompressBlock.X86_64
