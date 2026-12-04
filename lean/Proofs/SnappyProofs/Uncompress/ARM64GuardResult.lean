import SnappyProofs.Uncompress.ARM64Front

namespace Snappy.Uncompress.ARM64

open Arm64

def shortOutput (s : Invocation) (declared : Nat) : Prop := s.capacity < 24 + declared

structure DecodeReady (s : Invocation) (state : State) (declared used : Nat) : Prop where
  pc : state.pc = s.cpu.pc + 88#64
  running : state.status = .Running
  stack : state.sp = (frameRegion s).base
  length : state.readReg64 (.gpr 4) = BitVec.ofNat 64 declared
  consumed : state.readReg64 (.gpr 5) = BitVec.ofNat 64 used
  outputReg : state.readReg64 .x19 = s.outputBase
  sourceWord : state.mem.read64 (state.sp + 96#64) = s.input.base
  countWord : (state.mem.read64 (state.sp + 104#64)).toNat = s.bytes.toList.length
  image : Loaded s.cpu.pc state.mem
  framed : CellsWithin (frameRegion s) s.cpu.mem state.mem
  capacity : 24 + declared ≤ s.capacity

private theorem fixed_registers (base : Addr) (s : State) :
    (fixedResult base s).readReg64 (.gpr 4) = s.readReg64 (.gpr 4) ∧
    (fixedResult base s).readReg64 (.gpr 5) = s.readReg64 (.gpr 5) ∧
    (fixedResult base s).readReg64 .x19 = s.readReg64 .x19 := by
  simp [fixedResult, after_fixed_header, compare, State.setPC, State.setPState, State.advancePC,
    State.writeReg64, State.readReg64, RegFile.write, RegFile.read]

private theorem length_registers (base : Addr) (s : State) :
    (lengthResult base s).readReg64 (.gpr 4) = s.readReg64 (.gpr 4) ∧
    (lengthResult base s).readReg64 (.gpr 5) = s.readReg64 (.gpr 5) ∧
    (lengthResult base s).readReg64 .x19 = s.readReg64 .x19 := by
  simp [lengthResult, after_compare_length, compare, State.setPC, State.setPState, State.advancePC,
    State.writeReg64, State.readReg64, RegFile.read]

theorem pass_checks {s : Invocation} {finish : ReaderState} {steps : Nat} {wrapper : List Access}
    {reader : List ReaderEvent} {declared used : Nat} (entry : Entry s)
    (transition : ReadTransition s finish steps wrapper reader)
    (parsed : readerAnswer s = some (declared, used)) (capacity : ¬ shortOutput s declared) :
    Shaped s.cpu.pc (callerAddresses s) [15, 16, 17, 18, 19, 20, 21] finish.cpu (lengthCheck s.cpu.pc finish.cpu) ∧
      DecodeReady s (lengthCheck s.cpu.pc finish.cpu) declared used := by
  let base := s.cpu.pc
  let ready := checksStart base finish.cpu
  let fixed := fixedCheck base finish.cpu
  obtain ⟨loads, pc, running, stack, length, consumed, capacityReg, output, mem, image⟩ :=
    reads_capacity entry transition parsed
  have enough : 24 ≤ s.capacity := by unfold shortOutput at capacity; omega
  have minRoom : 24 ≤ (ready.readReg64 (.gpr 6)).toNat := by rw [capacityReg]; exact enough
  have fixedPC : fixed.pc = base + 80#64 := by
    change (if (ready.readReg64 (.gpr 6)).toNat < 24 then sizeRefusal base else base + 80#64) = _
    rw [ite_eq_right (Nat.not_lt.mpr minRoom)]
  have minTest := fixed_guard_shape (view := callerAddresses s) image running pc
  have length4 := (fixed_registers base ready).1.trans length
  have consumed5 := (fixed_registers base ready).2.1.trans consumed
  have output19 := (fixed_registers base ready).2.2.trans output
  have reg6 := available_output base ready minRoom
  have declaredFits := (Snappy.ReadLength.reference_result_invariants parsed).1
  have declaredNat : (fixed.readReg64 (.gpr 4)).toNat = declared := by
    change ((fixedResult base ready).readReg64 (.gpr 4)).toNat = _
    rw [length4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : declared < 2^64)]
  have finalGuard : ¬ (fixed.readReg64 (.gpr 6)).toNat < (fixed.readReg64 (.gpr 4)).toNat := by
    change ¬ ((fixedResult base ready).readReg64 (.gpr 6)).toNat < _
    rw [reg6, declaredNat, capacityReg]
    unfold shortOutput at capacity
    omega
  have lengthTest := length_guard_shape (view := callerAddresses s) (s := fixed) image running fixedPC
  have goodPC : (lengthCheck base finish.cpu).pc = base + 88#64 := by
    change (if (fixed.readReg64 (.gpr 6)).toNat < (fixed.readReg64 (.gpr 4)).toNat
      then sizeRefusal base else base + 88#64) = _
    rw [ite_eq_right finalGuard]
  have kept := length_registers base fixed
  have framed := reader_result_changes transition.reference
  obtain ⟨sourceWord, countWord⟩ := constructs_reader_span entry
  have originalLength : (readerSpan s).base + 8#64 = (frameRegion s).base + 104#64 := by
    simp [readerSpan, BitVec.add_assoc]
  rw [originalLength] at countWord
  refine ⟨loads.append (minTest.append lengthTest), goodPC, running, stack,
    kept.1.trans length4, kept.2.1.trans consumed5, kept.2.2.trans output19, ?_, ?_, image, ?_,
    Nat.le_of_not_gt capacity⟩
  · change ready.mem.read64 (ready.sp + 96#64) = _
    rw [stack, mem, reader_keeps_span parsed transition.reference 96 (by decide) (by decide)]
    exact sourceWord
  · change (ready.mem.read64 (ready.sp + 104#64)).toNat = _
    rw [stack, mem, reader_keeps_span parsed transition.reference 104 (by decide) (by decide)]
    exact countWord
  · change CellsWithin (frameRegion s) s.cpu.mem ready.mem
    rw [mem]
    exact framed

theorem fail_checks {s : Invocation} {finish : ReaderState} {steps : Nat} {wrapper : List Access}
    {reader : List ReaderEvent} {declared used : Nat} (entry : Entry s)
    (transition : ReadTransition s finish steps wrapper reader)
    (parsed : readerAnswer s = some (declared, used)) (capacity : shortOutput s declared) :
    let sites := if s.capacity < 24 then [15, 16, 17, 18, 19, 37] else [15, 16, 17, 18, 19, 20, 21, 37]
    ∃ terminal, Shaped s.cpu.pc (callerAddresses s) sites finish.cpu terminal ∧ terminal.pc = restoreEntry s.cpu.pc ∧ terminal.readReg64 .x0 = 1#64 ∧
      terminal.status = .Running ∧ terminal.sp = (frameRegion s).base ∧ terminal.mem = finish.cpu.mem ∧
      Loaded s.cpu.pc terminal.mem ∧
      CellsWithin (frameRegion s) s.cpu.mem terminal.mem := by
  let base := s.cpu.pc
  let ready := checksStart base finish.cpu
  let fixed := fixedCheck base finish.cpu
  obtain ⟨loads, pc, running, stack, length, _, capacityReg, _, mem, image⟩ :=
    reads_capacity entry transition parsed
  have minTest := fixed_guard_shape (view := callerAddresses s) image running pc
  have framed : CellsWithin (frameRegion s) s.cpu.mem ready.mem := by
    rw [mem]
    exact reader_result_changes transition.reference
  by_cases minimum : s.capacity < 24
  · have below : (ready.readReg64 (.gpr 6)).toNat < 24 := by rw [capacityReg]; exact minimum
    have refusal : fixed.pc = sizeRefusal base := by
      change (if (ready.readReg64 (.gpr 6)).toNat < 24 then sizeRefusal base else base + 80#64) = _
      rw [ite_eq_left below]
    have refuse := refuse_size_shape (view := callerAddresses s) (s := fixed) image running refusal
    have returnPC : (writeRegImm fixed .x0 1).pc = restoreEntry base := by
      simp [writeRegImm, State.advancePC, State.writeReg64, refusal, sizeRefusal, restoreEntry, BitVec.add_assoc]
    refine ⟨_, ?_, returnPC, ?_, running, stack, mem, image, framed⟩
    · rw [ite_eq_left minimum]
      exact loads.append (minTest.append refuse)
    · simp [writeRegImm, State.advancePC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  · have enough : 24 ≤ (ready.readReg64 (.gpr 6)).toNat := by rw [capacityReg]; omega
    have fixedPC : fixed.pc = base + 80#64 := by
      change (if (ready.readReg64 (.gpr 6)).toNat < 24 then sizeRefusal base else base + 80#64) = _
      rw [ite_eq_right (Nat.not_lt.mpr enough)]
    have lengthTest := length_guard_shape (view := callerAddresses s) (s := fixed) image running fixedPC
    have length4 := (fixed_registers base ready).1.trans length
    have declaredFits := (Snappy.ReadLength.reference_result_invariants parsed).1
    have declaredNat : (fixed.readReg64 (.gpr 4)).toNat = declared := by
      change ((fixedResult base ready).readReg64 (.gpr 4)).toNat = _
      rw [length4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : declared < 2^64)]
    have below : (fixed.readReg64 (.gpr 6)).toNat < (fixed.readReg64 (.gpr 4)).toNat := by
      change ((fixedResult base ready).readReg64 (.gpr 6)).toNat < _
      rw [available_output base ready enough, capacityReg, declaredNat]
      unfold shortOutput at capacity
      omega
    let tested := lengthCheck base finish.cpu
    have refusal : tested.pc = sizeRefusal base := by
      change (if (fixed.readReg64 (.gpr 6)).toNat < (fixed.readReg64 (.gpr 4)).toNat
        then sizeRefusal base else base + 88#64) = _
      rw [ite_eq_left below]
    have refuse := refuse_size_shape (view := callerAddresses s) (s := tested) image running refusal
    have returnPC : (writeRegImm tested .x0 1).pc = restoreEntry base := by
      simp [writeRegImm, State.advancePC, State.writeReg64, refusal, sizeRefusal, restoreEntry, BitVec.add_assoc]
    refine ⟨_, ?_, returnPC, ?_, running, stack, mem, image, framed⟩
    · rw [ite_eq_right minimum]
      exact loads.append (minTest.append (lengthTest.append refuse))
    · simp [writeRegImm, State.advancePC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]

end Snappy.Uncompress.ARM64
