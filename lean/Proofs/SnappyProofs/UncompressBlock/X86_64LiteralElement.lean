import SnappyProofs.UncompressBlock.X86_64LiteralValidate
import SnappyProofs.UncompressBlock.X86_64LongMetadata
import SnappyProofs.UncompressBlock.EthLibElements

namespace Snappy.UncompressBlock.X86_64

open X86

private theorem literal_ready {initial : CallState} {current : Cpu} {consumed : Nat}
    {produced : ByteArray} (entry : CallEntry initial)
    (position : Position initial.cpu current consumed produced)
    (pc : current.rip = initial.cpu.rip + 106#64) :
    ∃ final trace, trace.length ≤
      (if consumed + literalLength current ≤ sourceSize initial.cpu ∧
          produced.size + literalLength current ≤ outputSize initial.cpu then 8 * literalLength current + 13 else 13) ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧
      metadataTrace initial.cpu trace = [] ∧
      (if consumed + literalLength current ≤ sourceSize initial.cpu ∧
          produced.size + literalLength current ≤ outputSize initial.cpu then
        LoopEntry initial.cpu final (consumed + literalLength current)
          (produced ++ literalSlice initial.cpu consumed (literalLength current))
      else final.rip = initial.cpu.rip + 379#64 ∧ final.ms = none ∧
        CellsUnchangedOutsideOutput initial.cpu final ∧ final.regs.rsp = initial.cpu.regs.rsp) := by
  by_cases fits : consumed + literalLength current ≤ sourceSize initial.cpu ∧
      produced.size + literalLength current ≤ outputSize initial.cpu
  · simp only [fits]
    exact replay_literal_payload entry position pc fits.1 fits.2
  · simp only [fits, ite_false]
    have over : sourceSize initial.cpu < consumed + literalLength current ∨
        outputSize initial.cpu < produced.size + literalLength current := by omega
    obtain ⟨final, trace, n, replay, free, parsed, _, failedPC⟩ := replay_literal_validation entry position pc
    exact ⟨final, trace, by omega, replay, free.scopedReads _, free.metadata_none _, by simpa only [over, ite_true] using failedPC,
      parsed.running, parsed.outside, parsed.stack⟩

theorem replay_short_literal_body {initial : CallState} {current : Cpu} {consumed count : Nat}
    {produced : ByteArray} (entry : CallEntry initial)
    (position : Position initial.cpu current consumed produced)
    (atShort : current.rip = initial.cpu.rip + 54#64)
    (value : current.regs.rax = BitVec.ofNat 64 count) (small : count < 60) :
    ∃ final trace, trace.length ≤
      (if consumed + (count + 1) ≤ sourceSize initial.cpu ∧ produced.size + (count + 1) ≤ outputSize initial.cpu
       then 8 * (count + 1) + 15 else 15) ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧
      metadataTrace initial.cpu trace = [] ∧
      (if consumed + (count + 1) ≤ sourceSize initial.cpu ∧ produced.size + (count + 1) ≤ outputSize initial.cpu then
        LoopEntry initial.cpu final (consumed + (count + 1))
          (produced ++ literalSlice initial.cpu consumed (count + 1))
      else final.rip = initial.cpu.rip + 379#64 ∧ final.ms = none ∧
        CellsUnchangedOutsideOutput initial.cpu final ∧ final.regs.rsp = initial.cpu.regs.rsp) := by
  obtain ⟨prepared, first, firstLen, prelude, preludeFree, effect⟩ :=
    replay_short_length entry (position.image entry) position.running atShort value
  have pc : prepared.rip = initial.cpu.rip + 106#64 := by rw [effect] <;> rfl
  have regs : prepared.regs = current.regs.set .rdi (BitVec.ofNat 64 (count + 1)) := by rw [effect] <;> rfl
  have mem : prepared.mem = current.mem := by rw [effect] <;> rfl
  have live : prepared.ms = none := by rw [effect]; exact position.running
  have amount : literalLength prepared = count + 1 := by
    unfold literalLength
    rw [effect]
    change (BitVec.ofNat 64 (count + 1)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨final, remainder, bound, payload, restScope, restMetadata, result⟩ := literal_ready entry (position.after_rdi regs mem live) pc
  rw [amount] at bound result
  exact ⟨final, first ++ remainder, by
    rw [List.length_append, firstLen]
    by_cases fits : consumed + (count + 1) ≤ sourceSize initial.cpu ∧
        produced.size + (count + 1) ≤ outputSize initial.cpu
    · rw [ite_eq_left fits] at bound ⊢
      omega
    · rw [ite_eq_right fits] at bound ⊢
      omega, prelude.append payload,
      scopes_append position.outside prelude (preludeFree.scopedReads _) restScope,
      by simp [metadataTrace_append, preludeFree.metadata_none, restMetadata], result⟩

private theorem source_field_bytes {initial : CallState} {current : Cpu}
    (entry : CallEntry initial) (outside : CellsUnchangedOutsideOutput initial.cpu current)
    {consumed width : Nat} (fits : consumed + width ≤ sourceSize initial.cpu) :
    let slice := ((sourceBytes initial.cpu).drop consumed).take width
    ∀ index (inside : index < slice.length),
      current.mem.read (sourceBase initial.cpu + BitVec.ofNat 64 (consumed + index)) =
        (slice[index]'inside).toBitVec := by
  let slice := ((sourceBytes initial.cpu).drop consumed).take width
  change ∀ index (inside : index < slice.length), _
  intro index inside
  have size : slice.length = width := by
    simp [slice, sourceBytes, List.length_take, List.length_drop,
      Nat.min_eq_left (by omega : width ≤ sourceSize initial.cpu - consumed)]
  have input : consumed + index < sourceSize initial.cpu := by omega
  rw [outside.read_eq _ (fun write => entry.outputSeparate _ write (.inr (.inr (.inr (.inl ⟨_, input, rfl⟩)))))]
  simp [sourceBytes, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]

private theorem position_after_field {initial : CallState} {current final : Cpu} {consumed width : Nat}
    {produced : ByteArray} (position : Position initial.cpu current consumed produced)
    (source : final.regs.rdx = sourceBase initial.cpu + BitVec.ofNat 64 (consumed + width))
    (memory : final.mem = current.mem) (live : final.ms = none)
    (preserved : ∀ register : GPR, register ≠ .rax → register ≠ .rcx → register ≠ .rdx → register ≠ .rdi →
      register ≠ .rsi → final.regs.get register = current.regs.get register)
    (fits : consumed + width ≤ sourceSize initial.cpu) :
    Position initial.cpu final (consumed + width) produced := by
  refine ⟨rfl, live, fits, position.outputWithin, source, ?_, ?_, ?_, ?_, ?_, ?_, ?_, position.initialized.relocate memory⟩
  · exact (preserved .r8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans position.sourceEnd
  · exact (preserved .r9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans position.outputStart
  · exact (preserved .r10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans position.outputEnd
  · exact (preserved .r11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans position.outputCursor
  · intro index inside
    change final.mem.read _ = _
    rw [memory]
    exact position.outputPrefix index inside
  · exact position.outside.relocate memory
  · exact (preserved .rsp (by decide) (by decide) (by decide) (by decide) (by decide)).trans position.stack

private theorem wideField_bound {bytes : List UInt8} (small : bytes.length ≤ 4) :
    EthLib.Base.ByteOrder.ofLE bytes.toArray.toVector + 1 < 2 ^ 64 := by
  have low := EthLib.Base.ByteOrder.ofLE_lt bytes.toArray.toVector
  have size : bytes.toArray.size ≤ 4 := by simpa using small
  have fit := Nat.pow_le_pow_right (by decide : 0 < 256) size
  omega

theorem replay_long_literal_body {initial : CallState} {current : Cpu} {consumed count : Nat}
    {produced : ByteArray} (entry : CallEntry initial)
    (position : Position initial.cpu current consumed produced)
    (atLong : current.rip = initial.cpu.rip + 60#64)
    (value : current.regs.rax = BitVec.ofNat 64 count) (large : 60 ≤ count) (small : count < 64) :
    let width := count - 59
    let length := fieldValue ((sourceBytes initial.cpu).drop consumed) width + 1
    ∃ final trace, trace.length ≤
      (if consumed + width + length ≤ sourceSize initial.cpu ∧ produced.size + length ≤ outputSize initial.cpu
       then 8 * length + 49 else 49) ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧
      metadataTrace initial.cpu trace =
        (if consumed + width ≤ sourceSize initial.cpu then
          (((sourceBytes initial.cpu).drop consumed).take width).map UInt8.toNat else []) ∧
      (if consumed + width + length ≤ sourceSize initial.cpu ∧ produced.size + length ≤ outputSize initial.cpu then
        LoopEntry initial.cpu final (consumed + width + length)
          (produced ++ literalSlice initial.cpu (consumed + width) length)
      else final.rip = initial.cpu.rip + 379#64 ∧ final.ms = none ∧
        CellsUnchangedOutsideOutput initial.cpu final ∧ final.regs.rsp = initial.cpu.regs.rsp) := by
  let width := count - 59
  let bytes := ((sourceBytes initial.cpu).drop consumed).take width
  let length := fieldValue ((sourceBytes initial.cpu).drop consumed) width + 1
  change ∃ final trace, trace.length ≤
      (if consumed + width + length ≤ sourceSize initial.cpu ∧ produced.size + length ≤ outputSize initial.cpu
       then 8 * length + 49 else 49) ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧
    metadataTrace initial.cpu trace =
      (if consumed + width ≤ sourceSize initial.cpu then bytes.map UInt8.toNat else []) ∧
    (if consumed + width + length ≤ sourceSize initial.cpu ∧ produced.size + length ≤ outputSize initial.cpu then
      LoopEntry initial.cpu final (consumed + width + length)
        (produced ++ literalSlice initial.cpu (consumed + width) length)
    else final.rip = initial.cpu.rip + 379#64 ∧ final.ms = none ∧
      CellsUnchangedOutsideOutput initial.cpu final ∧ final.regs.rsp = initial.cpu.regs.rsp)
  have positive : 0 < width := by dsimp only [width]; omega
  have widthSmall : width ≤ 4 := by dsimp only [width]; omega
  obtain ⟨counted, first, firstLen, setWidth, widthFree, widthEffect⟩ :=
    replay_long_width (initial := initial) (position.image entry) position.running atLong value large
  have countPC : counted.rip = initial.cpu.rip + 64#64 := by rw [widthEffect] <;> rfl
  have countedRegs : counted.regs = current.regs.set .rsi (BitVec.ofNat 64 width) := by rw [widthEffect] <;> rfl
  have countedMem : counted.mem = current.mem := by rw [widthEffect] <;> rfl
  have countedRunning : counted.ms = none := by rw [widthEffect]; exact position.running
  have countedPosition := position.after_rsi countedRegs countedMem countedRunning
  obtain ⟨checked, checks, checkLen, checkedRange, rangeFree, rangePC, rangeRegs, rangeMem, rangeLive⟩ :=
    replay_limit .longField entry (countedPosition.image entry) countedRunning countPC
  have checkedPosition := countedPosition.after_rax rangeRegs rangeMem rangeLive
  have sourceRoom : (LimitCheck.longField.available counted).toNat = sourceSize initial.cpu - consumed := by
    change (counted.regs.r8 - counted.regs.rdx).toNat = _
    rw [countedPosition.sourceEnd, countedPosition.sourceCursor]
    exact span_distance _ position.sourceWithin (by have := entry.sourceEnd; omega)
  have amount : (LimitCheck.longField.amount counted).toNat = width := by
    change counted.regs.rsi.toNat = _
    rw [countedRegs]
    change (BitVec.ofNat 64 width).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [sourceRoom, amount] at rangePC
  by_cases tooShort : sourceSize initial.cpu < consumed + width
  · have within := position.sourceWithin
    have refuses : sourceSize initial.cpu - consumed < width := by omega
    have notPayload : ¬ (consumed + width + length ≤ sourceSize initial.cpu ∧
        produced.size + length ≤ outputSize initial.cpu) := by omega
    refine ⟨checked, first ++ checks, by rw [List.length_append, ite_eq_right notPayload]; omega, setWidth.append checkedRange,
      (widthFree.append rangeFree).scopedReads _,
      by simp [(widthFree.append rangeFree).metadata_none, Nat.not_le.mpr tooShort], ?_⟩
    rw [ite_eq_right notPayload]
    exact ⟨by simpa [refuses] using rangePC, rangeLive, checkedPosition.outside, checkedPosition.stack⟩
  · have fits : consumed + width ≤ sourceSize initial.cpu := by omega
    have enough : ¬ sourceSize initial.cpu - consumed < width := by omega
    rw [ite_eq_right enough] at rangePC
    have size : bytes.length = width := by
      simp [bytes, sourceBytes, List.length_take, List.length_drop,
        Nat.min_eq_left (by omega : width ≤ sourceSize initial.cpu - consumed)]
    obtain ⟨started, setup, setupLen, setupTrace, setupFree, readPC, setupRegs, setupMem, setupLive⟩ :=
      replay_initialize_long_field (initial := initial) (checkedPosition.image entry) rangeLive rangePC
    have startedPosition : Position initial.cpu started consumed produced := by
      apply checkedPosition.relocate setupMem setupLive <;> rw [setupRegs] <;> rfl
    have nonempty : bytes ≠ [] := by
      intro empty
      rw [empty] at size
      change 0 = width at size
      omega
    have start : LengthWork initial.cpu started consumed [] bytes := by
      refine ⟨setupLive, startedPosition.sourceCursor, ?_, ?_, ?_, ?_, ?_,
        source_field_bytes entry startedPosition.outside fits, startedPosition.outside⟩
      · rw [setupRegs]
        rfl
      · rw [setupRegs, size, rangeRegs, countedRegs]
        rfl
      · rw [setupRegs]
        rfl
      · simpa [size] using widthSmall
      · simpa [size] using fits
    obtain ⟨decoded, loads, loadLen, fieldRead, fieldScope, fieldMetadata, nextPC, source, lengthBits, readMem, readLive, stable⟩ :=
      replay_long_metadata entry bytes nonempty start readPC
    rw [size] at source loadLen
    have decodedPosition := position_after_field startedPosition source readMem readLive stable fits
    obtain ⟨prepared, add, addLen, added, addFree, bodyPC, bodyRegs, bodyMem, bodyLive⟩ :=
      replay_decoded_length (initial := initial) (decodedPosition.image entry) readLive nextPC
    have bodyPosition := decodedPosition.after_rdi bodyRegs bodyMem bodyLive
    have readyLength : literalLength prepared = length := by
      unfold literalLength
      rw [bodyRegs]
      change (decoded.regs.rdi + 1#64).toNat = length
      simp only [List.nil_append] at lengthBits
      rw [lengthBits, BitVec.toNat_add, ARM64.length_bits_nat bytes (by omega)]
      change (EthLib.Base.ByteOrder.ofLE bytes.toArray.toVector + 1) % 2 ^ 64 = length
      rw [Nat.mod_eq_of_lt (wideField_bound (by omega))]
      rfl
    obtain ⟨final, rest, restBound, replay, restScope, restMetadata, result⟩ := literal_ready entry bodyPosition bodyPC
    rw [readyLength] at restBound result
    have prelude := (((setWidth.append checkedRange).append setupTrace).append fieldRead).append added
    have beginScope := ((widthFree.append rangeFree).append setupFree).scopedReads (initial := initial.cpu)
    have prefixScope := ScopedReads.append_any (ScopedReads.append_any beginScope fieldScope) addFree.scopedReads
    exact ⟨final, first ++ checks ++ setup ++ loads ++ add ++ rest,
      by
        simp only [List.length_append, firstLen, checkLen, setupLen, loadLen, addLen]
        by_cases fits : consumed + width + length ≤ sourceSize initial.cpu ∧
            produced.size + length ≤ outputSize initial.cpu
        · rw [ite_eq_left fits] at restBound ⊢
          omega
        · rw [ite_eq_right fits] at restBound ⊢
          omega,
      prelude.append replay, scopes_append position.outside prelude (prefixScope _) restScope,
      by simp [metadataTrace_append, widthFree.metadata_none, rangeFree.metadata_none,
        setupFree.metadata_none, fieldMetadata, addFree.metadata_none, restMetadata, fits], result⟩


end Snappy.UncompressBlock.X86_64
