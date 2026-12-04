import SnappyProofs.UncompressBlock.ARM64Silent
import SnappyProofs.UncompressBlock.ARM64LongMetadata
import SnappyProofs.UncompressBlock.ARM64LiteralValidate

namespace Snappy.UncompressBlock.ARM64

open Arm64

private def longCount : Instr := .addSubImm .W64 .SUB (.gpr 10) (.gpr 9) 59 false
private def clearLength : Instr := .moveWide .W64 .MOVZ (.gpr 9) 0 0
private def clearShift : Instr := .moveWide .W64 .MOVZ (.gpr 12) 0 0
private def literalLengthIncrement : Instr := .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false

private theorem setup_decodes :
    decoded 15 = some longCount ∧ decoded 19 = some clearLength ∧
      decoded 20 = some clearShift ∧ decoded 27 = some literalLengthIncrement := by
  decide +kernel

def literalFieldWidth (state : State) : Nat := (state.regs.regs 9#5).toNat - 59

private def widthState (state : State) : State :=
  { state with regs := state.regs.write 10 (state.regs.regs 9#5 - 59), pc := state.pc + 4 }

private theorem width_effect (base : Address) (state : State) :
    (program base).evalInst longCount state = widthState state := by
  have result : (AddWithCarry64 (state.regs.regs 9#5) 18446744073709551556#64 true).1 =
      state.regs.regs 9#5 - 59#64 := subtract_word _ 59#64
  simp [Program.evalInst, execInstWithSvc, longCount, widthState, evalAddSub, State.readReg,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC, RegFile.read, result]

private theorem width_value (state : State) (lower : 60 ≤ (state.regs.regs 9#5).toNat) :
    (widthState state).regs.regs 10#5 = BitVec.ofNat 64 (literalFieldWidth state) := by
  change state.regs.regs 9#5 - BitVec.ofNat 64 59 = BitVec.ofNat 64 ((state.regs.regs 9#5).toNat - 59)
  have word := BitVec.ofNat_sub_ofNat_of_le (w := 64) (state.regs.regs 9#5).toNat 59
    (by decide) (by omega)
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using word


def afterLongWidthGuard (base : Address) (state : State) : State :=
  LengthGuard.literalExtra.after base (widthState state)

/-- The long-length form checks all of its one to four metadata bytes before
fetching any of them. Truncation takes the actual corruption exit. -/
theorem replay_long_width_guard {initial current : State} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (payload : PayloadPosition initial current consumed produced)
    (sourceEnd : current.regs.regs 3#5 = sourceBase initial + BitVec.ofNat 64 (sourceSize initial))
    (pc : current.pc = initial.pc + 60#64)
    (lower : 60 ≤ (current.regs.regs 9#5).toNat) (upper : (current.regs.regs 9#5).toNat ≤ 63) :
    ∃ trace, TracedSteps initial.pc 4 trace current (afterLongWidthGuard initial.pc current) ∧
      (afterLongWidthGuard initial.pc current).pc = initial.pc +
        (if sourceSize initial < consumed + literalFieldWidth current then 372#64 else 76#64) := by
  have loaded := loaded_outside_output entry payload.outside
  have count := TracedSteps.single (by decide : 15 < 95) setup_decodes.1 payload.running loaded pc
  rw [width_effect] at count
  let width := widthState current
  have widthPC : width.pc = initial.pc + BitVec.ofNat 64 (4 * LengthGuard.literalExtra.index) := by
    change current.pc + 4#64 = _
    simp [pc, LengthGuard.index, BitVec.add_assoc]
  have widthRunning : width.status = .Running := payload.running
  have widthLoaded : ImageLoaded initial.pc width.mem := loaded
  obtain ⟨guardTrace, checked⟩ :=
    replay_length_guard LengthGuard.literalExtra widthRunning widthLoaded widthPC
  have extent64 : sourceSize initial < 2 ^ 64 := by have extent := entry.sourceExtent; omega
  have available : (LengthGuard.literalExtra.remaining width).toNat = sourceSize initial - consumed := by
    change (current.regs.regs 3#5 - current.regs.regs 2#5).toNat = _
    rw [sourceEnd, payload.cursors.source]
    exact span_distance _ payload.cursors.sourceWithin extent64
  have word : (width.regs.regs 10#5).toNat = literalFieldWidth current := by
    rw [width_value current lower, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold literalFieldWidth; omega)]
  have refused : LengthGuard.literalExtra.refused width = true ↔
      sourceSize initial < consumed + literalFieldWidth current := by
    rw [LengthGuard.refused_iff, available]
    change sourceSize initial - consumed < (width.regs.regs 10#5).toNat ↔ _
    rw [word]
    have inside := payload.cursors.sourceWithin
    omega
  refine ⟨_, count.append checked, ?_⟩
  by_cases short : sourceSize initial < consumed + literalFieldWidth current
  · have bad := refused.mpr short
    change LengthGuard.literalExtra.refused (widthState current) = true at bad
    simp [afterLongWidthGuard, LengthGuard.after, bad, short]
  · have good : LengthGuard.literalExtra.refused width = false := by
      cases test : LengthGuard.literalExtra.refused width
      · rfl
      · exact False.elim (short (refused.mp test))
    change LengthGuard.literalExtra.refused (widthState current) = false at good
    simp [afterLongWidthGuard, LengthGuard.after, LengthGuard.index, good, short]

private def clearedLength (state : State) : State :=
  { state with regs := state.regs.write 9 0, pc := state.pc + 4 }

def clearedMetadata (state : State) : State :=
  { clearedLength state with regs := (clearedLength state).regs.write 12 0, pc := state.pc + 8 }

private theorem clear_length_effect (base : Address) (state : State) :
    (program base).evalInst clearLength state = clearedLength state := by
  simp [Program.evalInst, execInstWithSvc, clearLength, clearedLength, State.writeReg,
    State.writeReg64, State.advancePC]

private theorem clear_shift_effect (base : Address) (state : State) :
    (program base).evalInst clearShift (clearedLength state) = clearedMetadata state := by
  simp [Program.evalInst, execInstWithSvc, clearShift, clearedMetadata, clearedLength, State.writeReg,
    State.writeReg64, State.advancePC, BitVec.add_assoc]

private theorem replay_clear_length {base : Address} {state : State}
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem) (pc : state.pc = base + 76#64) :
    ∃ trace, TracedSteps base 2 trace state (clearedMetadata state) := by
  have clear := TracedSteps.single (by decide : 19 < 95) setup_decodes.2.1 running loaded pc
  rw [clear_length_effect] at clear
  let next := clearedLength state
  have nextPC : next.pc = base + 80#64 := by
    change state.pc + 4#64 = _
    simp [pc, BitVec.add_assoc]
  have nextRunning : next.status = .Running := running
  have nextLoaded : ImageLoaded base next.mem := loaded
  have reset := TracedSteps.single (by decide : 20 < 95) setup_decodes.2.2.1 nextRunning nextLoaded nextPC
  rw [clear_shift_effect] at reset
  exact ⟨_, clear.append reset⟩

def metadataSlice (initial : State) (consumed width : Nat) : List UInt8 :=
  ((sourceBytes initial).drop consumed).take width

private theorem metadata_size (initial : State) {consumed width : Nat}
    (available : consumed + width ≤ sourceSize initial) :
    (metadataSlice initial consumed width).length = width := by
  simp [metadataSlice, sourceBytes, List.length_take, List.length_drop,
    Nat.min_eq_left (by omega : width ≤ sourceSize initial - consumed)]

def finalLongLength (state : State) : State :=
  { state with regs := state.regs.write 9 (state.regs.regs 9#5 + 1), pc := state.pc + 4 }

private theorem increment_length_effect (base : Address) (state : State) :
    (program base).evalInst literalLengthIncrement state = finalLongLength state := by
  simp [Program.evalInst, execInstWithSvc, literalLengthIncrement, finalLongLength, State.readReg,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC, RegFile.read, evalAddSub, add_word]

/-- Read the complete long-literal length field after validating its extent,
then return the same little-endian length, plus one, that EthLib reads. -/
theorem replay_long_literal_length {initial current : State} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (payload : PayloadPosition initial current consumed produced)
    (sourceEnd : current.regs.regs 3#5 = sourceBase initial + BitVec.ofNat 64 (sourceSize initial))
    (pc : current.pc = initial.pc + 60#64)
    (lower : 60 ≤ (current.regs.regs 9#5).toNat) (upper : (current.regs.regs 9#5).toNat ≤ 63)
    (fits : consumed + literalFieldWidth current ≤ sourceSize initial) :
    let field := metadataSlice initial consumed (literalFieldWidth current)
    ∃ final trace, MetadataRun initial.pc (7 + 6 * field.length) trace (field.map fun byte => byte.toBitVec.zeroExtend 64) current final ∧
      final.pc = initial.pc + 112#64 ∧
      final.regs.regs 2#5 = sourceBase initial + BitVec.ofNat 64 (consumed + field.length) ∧
      (final.regs.regs 9#5).toNat = EthLib.Base.ByteOrder.ofLE field.toArray.toVector + 1 ∧
      final.mem = current.mem ∧ final.status = .Running ∧
      (∀ index : BitVec 5, index = 3 ∨ index = 4 ∨ index = 5 ∨ index = 6 →
        final.regs.regs index = current.regs.regs index) := by
  obtain ⟨guardTrace, guard, target⟩ :=
    replay_long_width_guard entry payload sourceEnd pc lower upper
  have guard := guard.silent payload.running (by decide : 15 < 95) pc (by decide)
  let initialized := afterLongWidthGuard initial.pc current
  have atClear : initialized.pc = initial.pc + 76#64 := by
    exact (by simpa [Nat.not_lt.mpr fits] using target)
  have running : initialized.status = .Running := payload.running
  have loaded : ImageLoaded initial.pc initialized.mem := loaded_outside_output entry payload.outside
  obtain ⟨resetTrace, reset⟩ := replay_clear_length running loaded atClear
  have reset := reset.silent running (by decide : 19 < 95) atClear (by decide)
  let body := clearedMetadata initialized
  let field := metadataSlice initial consumed (literalFieldWidth current)
  have size : field.length = literalFieldWidth current := metadata_size initial fits
  have positive : 0 < field.length := by rw [size]; unfold literalFieldWidth; omega
  have small : field.length ≤ 4 := by rw [size]; unfold literalFieldWidth; omega
  have atRead : body.pc = initial.pc + 84#64 := by
    change initialized.pc + 8#64 = _
    simp [atClear, BitVec.add_assoc]
  have bodySource : body.regs.regs 2#5 = sourceBase initial + BitVec.ofNat 64 consumed := by
    simp [body, clearedMetadata, clearedLength, RegFile.write]
    change (LengthGuard.literalExtra.after initial.pc (widthState current)).regs.regs 2#5 = _
    rw [LengthGuard.keeps_reg _ _ _ _ (by decide)]
    exact payload.cursors.source
  have bodyWidth : body.regs.regs 10#5 = BitVec.ofNat 64 field.length := by
    simp [body, clearedMetadata, clearedLength, RegFile.write]
    change (LengthGuard.literalExtra.after initial.pc (widthState current)).regs.regs 10#5 = _
    rw [LengthGuard.keeps_reg _ _ _ _ (by decide), width_value current lower, size]
  have work : LengthWork initial body consumed [] field := by
    refine ⟨running, bodySource, ?_, bodyWidth, ?_, by simpa using small, by rwa [size],
      ?_, payload.outside⟩
    · change 0#64 = lengthBits []
      rfl
    · simp [body, clearedMetadata, clearedLength, RegFile.write]
    · intro index inside
      have available : consumed + index < sourceSize initial := by omega
      change current.mem.read8 (sourceBase initial + BitVec.ofNat 64 (consumed + index)) = _
      rw [source_byte_preserved entry payload.outside _ available]
      simp [field, metadataSlice, sourceBytes, List.getElem_take, List.getElem_drop,
        List.getElem_map, List.getElem_range]
  obtain ⟨beforeAdd, fieldTrace, parsed, finishPC, cursor, accum, sameMem, live, stable⟩ :=
    replay_long_metadata entry field (by intro empty; simp [empty] at positive) work atRead
  have addLoaded : ImageLoaded initial.pc beforeAdd.mem := sameMem.symm ▸ loaded
  have add := MetadataRun.singleSilent (by decide : 27 < 95) setup_decodes.2.2.2 live addLoaded finishPC (by decide)
  rw [increment_length_effect] at add
  let final := finalLongLength beforeAdd
  have finalPC : final.pc = initial.pc + 112#64 := by
    change beforeAdd.pc + 4#64 = _
    simp [finishPC, BitVec.add_assoc]
  have finalLength : (final.regs.regs 9#5).toNat = EthLib.Base.ByteOrder.ofLE field.toArray.toVector + 1 := by
    have exactLength : (beforeAdd.regs.regs 9#5).toNat = EthLib.Base.ByteOrder.ofLE field.toArray.toVector := by
      rw [accum, List.nil_append, length_bits_nat field (by omega)]
    have range : EthLib.Base.ByteOrder.ofLE field.toArray.toVector < 256 ^ 4 := by
      have fieldRange := EthLib.Base.ByteOrder.ofLE_lt field.toArray.toVector
      have fitsWidth : field.toArray.size ≤ 4 := by simpa using small
      exact Nat.lt_of_lt_of_le fieldRange (Nat.pow_le_pow_right (by decide) fitsWidth)
    change (beforeAdd.regs.regs 9#5 + 1#64).toNat = _
    rw [BitVec.toNat_add, exactLength]
    change (EthLib.Base.ByteOrder.ofLE field.toArray.toVector + 1) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨final, ((guardTrace ++ resetTrace) ++ fieldTrace) ++ instructionAccess beforeAdd literalLengthIncrement,
    ?_, finalPC, ?_, finalLength, sameMem, live, ?_⟩
  · have path := ((guard.append reset).append parsed).append add
    rw [show (4 + 2 + 6 * field.length) + 1 = 7 + 6 * field.length by omega] at path
    simpa only [List.nil_append, List.append_nil] using path
  · change beforeAdd.regs.regs 2#5 = sourceBase initial + BitVec.ofNat 64 (consumed + field.length)
    exact cursor

  · intro index coordinate
    have registerSafe : index ≠ 2#5 ∧ index ≠ 9#5 ∧ index ≠ 10#5 ∧ index ≠ 11#5 ∧ index ≠ 12#5 := by
      rcases coordinate with h | h | h | h <;> subst index <;> decide
    obtain ⟨sourceSafe, lengthSafe, widthSafe, valueSafe, shiftSafe⟩ := registerSafe
    simp only [final, finalLongLength, RegFile.write, show index ≠ (9 : BitVec 5) from lengthSafe,
      ↓reduceIte]
    rw [stable index sourceSafe lengthSafe widthSafe valueSafe shiftSafe]
    simp only [body, clearedMetadata, clearedLength, RegFile.write,
      show index ≠ (12 : BitVec 5) from shiftSafe, show index ≠ (9 : BitVec 5) from lengthSafe,
      ↓reduceIte]
    change (LengthGuard.literalExtra.after initial.pc (widthState current)).regs.regs index = _
    rw [LengthGuard.keeps_reg _ _ _ _ valueSafe]
    simp [widthState, RegFile.write, widthSafe]

end Snappy.UncompressBlock.ARM64
