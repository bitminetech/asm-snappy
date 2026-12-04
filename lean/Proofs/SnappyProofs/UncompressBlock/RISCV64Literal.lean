import SnappyProofs.UncompressBlock.RISCV64Position
import SnappyProofs.UncompressBlock.RISCV64Range
import SnappyProofs.UncompressBlock.RISCV64TransferExit

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event containsOffset separatedPoint afterJump)

def AtRefusal (call : Invocation) (current : View) : Prop :=
  current.registers.pc = call.place.code + 298#64 ∧ Live call current ∧
  ∀ r, PreservedRegister r → current.registers.reg r = call.start.registers.reg r

theorem RangeResult.stable {call : Invocation} {before after : View} {check : RangeCheck} {trace : List Event}
    (result : RangeResult call check before after trace) (r : Reg) (other : r ≠ check.scratch) :
    after.registers.reg r = before.registers.reg r := by
  rw [result.registers]
  change (before.registers.put check.scratch (check.available before.registers)).reg r = _
  rw [reg_put]
  by_cases zero : r = (0 : Reg)
  · subst r
    rfl
  · rw [ite_eq_right zero, ite_eq_right other]

theorem Position.after_range {call : Invocation} {before after : View} {check : RangeCheck}
    {consumed : Nat} {produced : ByteArray} {trace : List Event}
    (p : Position call before consumed produced) (result : RangeResult call check before after trace) :
    Position call after consumed produced := by
  refine ⟨result.live, p.inputBound, p.outputBound, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (result.stable 12 (by cases check <;> decide)).trans p.source
  · exact (result.stable 13 (by cases check <;> decide)).trans p.inputEnd
  · exact (result.stable 14 (by cases check <;> decide)).trans p.outputBase
  · exact (result.stable 15 (by cases check <;> decide)).trans p.outputEnd
  · exact (result.stable 16 (by cases check <;> decide)).trans p.output
  · rw [result.memory]
    exact p.initialized
  · intro r reserved
    have different : r ≠ check.scratch := by
      intro same
      subst r
      exact (show ¬PreservedRegister check.scratch from by cases check <;> decide) reserved
    exact (result.stable r different).trans (p.abi r reserved)

theorem distance_nat (base : Addr) {low high : Nat} (ordered : low ≤ high) (fits : high < 2 ^ 64) :
    (addressAt base high - addressAt base low).toNat = high - low := by
  have cancel : addressAt base high - addressAt base low =
      BitVec.ofNat 64 high - BitVec.ofNat 64 low := by
    unfold addressAt
    bv_omega
  rw [cancel, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) ordered, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

def literalBytes (call : Invocation) (consumed length : Nat) : List UInt8 :=
  (call.place.input.drop consumed).take length

private theorem exact_literal_size {call : Invocation} (entry : Entry call) {consumed length : Nat}
    (fits : consumed + length ≤ call.place.source.size) :
    (literalBytes call consumed length).length = length := by
  simp [literalBytes, entry.inputSize, Nat.min_eq_left (by omega : length ≤ call.place.source.size - consumed)]

def literalSchedule (place : Placement) (consumed produced length : Nat) : List Event :=
  rangeSchedule place.code .literalInput ++
    if consumed + length ≤ place.source.size then
      rangeSchedule place.code .literalOutput ++
        if produced + length ≤ place.output.size then
          transferSchedule place.code .literal (addressAt place.source.base consumed)
            (addressAt place.output.base produced) length ++ [scheduled place.code 124]
        else []
    else []

theorem literal_copy {call : Invocation} {current : View} {consumed length : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = call.place.code + 104#64)
    (registerCount : current.registers.reg remainingReg = BitVec.ofNat 64 length)
    (inputFits : consumed + length ≤ call.place.source.size)
    (outputFits : produced.size + length ≤ call.place.output.size) :
    ∃ next trace, trace.length = 7 * length + 2 ∧
      trace = transferSchedule call.place.code .literal (addressAt call.place.source.base consumed)
        (addressAt call.place.output.base produced.size) length ++ [scheduled call.place.code 124] ∧ ScopedPath call.place trace current.machine next.machine ∧
      LoopEntry call next (consumed + length) (produced ++ (literalBytes call consumed length).toByteArray) := by
  have bounded : length < 2 ^ 64 := by have := entry.outputEnd; omega
  have word : produced.size + length < 2 ^ 64 := by have := entry.outputEnd; omega
  have readAt (i : Nat) (inside : i < length) : call.place.source.contains
      (addressAt call.place.source.base (consumed + i)) 1 :=
    containsOffset entry.sourceValid (by omega) (by decide)
  have writeAt (i : Nat) (inside : i < length) : call.place.output.contains
      (addressAt call.place.output.base (produced.size + i)) 1 :=
    containsOffset entry.outputValid (by omega) (by decide)
  have feed : ∀ i < length, PermittedRead call.place
      (current.registers.reg Transfer.literal.source + BitVec.ofNat 64 i) 1 := by
    intro i inside
    change PermittedRead call.place (current.registers.reg 12 + BitVec.ofNat 64 i) 1
    rw [p.source, address_add]
    exact .inr (.inr (.inl (readAt i inside)))
  have store : ∀ i < length, PermittedWrite call.place
      (current.registers.reg destinationReg + BitVec.ofNat 64 i) 1 := by
    intro i inside
    change PermittedWrite call.place (current.registers.reg 16 + BitVec.ofNat 64 i) 1
    rw [p.output, address_add]
    exact writeAt i inside
  obtain ⟨after, first, transferred⟩ := replay_transfer_loop .literal entry length p.machine pc
    registerCount bounded feed store
  have next := replay_transfer_retry .literal entry transferred.live transferred.exit
  let final : View := ⟨afterJump after.machine after.registers (call.place.code + 14#64),
    { after.registers with pc := call.place.code + 14#64 }, after.memory⟩
  have unchanged (r : Reg) (a : r ≠ 12) (b : r ≠ 16) (c : r ≠ 6) (d : r ≠ 28) :
      final.registers.reg r = current.registers.reg r :=
    transferred.other r a b c d
  let bytes := literalBytes call consumed length
  have literalSize : bytes.length = length := exact_literal_size entry inputFits
  have outSize : (produced ++ bytes.toByteArray).size = produced.size + length := by
    simp [literalSize]
  have pureRead (i : Nat) (inside : i < bytes.length) :
      current.memory.read8 (current.registers.reg 12 + BitVec.ofNat 64 i) =
        (bytes[i]'inside).toBitVec := by
    have valid : i < length := by omega
    rw [p.source, address_add, p.machine.read8_eq]
    · have sourceByte := entry.inputBytes (consumed + i) (by rw [entry.inputSize]; omega)
      exact sourceByte.trans (by simp [bytes, literalBytes, List.getElem_take, List.getElem_drop])
    · exact entry.readOnly (region := call.place.source) (by simp) (readAt i valid)
  have disjoint (i : Nat) (inSource : i < bytes.length) (j : Nat) (inOutput : j < bytes.length) :
      current.registers.reg 12 + BitVec.ofNat 64 i ≠
        call.place.output.base + BitVec.ofNat 64 (produced.size + j) := by
    rw [p.source, address_add]
    intro same
    have written := writeAt j (by omega)
    have loaded := readAt i (by omega)
    change addressAt call.place.source.base (consumed + i) = addressAt call.place.output.base (produced.size + j) at same
    exact separatedPoint (entry.separated call.place.source (by simp)) written (same ▸ loaded)
  have memoryView := transfer_literal_reference p.initialized bytes pureRead disjoint (by omega)
  have bytesFinal : ByteView final.memory call.place.output.base (produced ++ bytes.toByteArray) := by
    change ByteView after.memory _ _
    rw [literalSize] at memoryView
    have dest : call.place.output.base + BitVec.ofNat 64 produced.size = current.registers.reg 16 := p.output.symm
    rw [dest] at memoryView
    rw [transferred.memory]
    exact memoryView
  refine ⟨final, _, ?_, ?_, transferred.replay.append next.1,
    ⟨⟨next.2, inputFits, by rwa [outSize], ?_, ?_, ?_, ?_, ?_, bytesFinal, ?_⟩, rfl⟩⟩
  · rw [List.length_append, transferred.bound]
    rfl
  · rw [transferred.schedule, transfer_retry_event .literal transferred.exit]
    change _ = transferSchedule _ _ _ _ _ ++ _
    have source : current.registers.reg Transfer.literal.source = _ := p.source
    have dest : current.registers.reg destinationReg = _ := p.output
    rw [source, dest]
    rfl
  · change after.registers.reg 12 = _
    have cursor := transferred.source
    change after.registers.reg 12 = current.registers.reg 12 + _ at cursor
    rw [cursor, p.source, address_add]
  · exact (unchanged 13 (by decide) (by decide) (by decide) (by decide)).trans p.inputEnd
  · exact (unchanged 14 (by decide) (by decide) (by decide) (by decide)).trans p.outputBase
  · exact (unchanged 15 (by decide) (by decide) (by decide) (by decide)).trans p.outputEnd
  · change after.registers.reg 16 = _
    rw [outSize]
    have cursor := transferred.destination
    change after.registers.reg 16 = current.registers.reg 16 + _ at cursor
    rw [cursor, p.output, address_add]
  · intro r saved
    have exclude (n : Reg) (volatile : ¬PreservedRegister n) : r ≠ n :=
      fun same => volatile (same ▸ saved)
    exact (unchanged r (exclude 12 (by decide)) (exclude 16 (by decide))
      (exclude 6 (by decide)) (exclude 28 (by decide))).trans (p.abi r saved)

theorem replay_literal_body {call : Invocation} {current : View} {consumed length : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = call.place.code + 88#64)
    (registerCount : current.registers.reg remainingReg = BitVec.ofNat 64 length) (word : length < 2 ^ 64) :
    ∃ next trace, trace.length ≤
      (if consumed + length ≤ call.place.source.size ∧ produced.size + length ≤ call.place.output.size
        then 7 * length + 6 else 4) ∧
      trace = literalSchedule call.place consumed produced.size length ∧
      ScopedPath call.place trace current.machine next.machine ∧
      (if consumed + length ≤ call.place.source.size ∧ produced.size + length ≤ call.place.output.size
        then LoopEntry call next (consumed + length) (produced ++ (literalBytes call consumed length).toByteArray)
        else AtRefusal call next) := by
  obtain ⟨sourceChecked, first, sourceGuard⟩ := replay_range .literalInput entry p.machine pc
  have sourcePosition := p.after_range sourceGuard
  have countSource : sourceChecked.registers.reg remainingReg = BitVec.ofNat 64 length :=
    (sourceGuard.stable remainingReg (by decide)).trans registerCount
  have inputRefuses : RangeCheck.literalInput.refuses current.registers ↔ call.place.source.size < consumed + length := by
    change (current.registers.reg 13 - current.registers.reg 12).toNat <
      (current.registers.reg remainingReg).toNat ↔ _
    rw [p.inputEnd, p.source, distance_nat _ p.inputBound (by have := entry.sourceEnd; omega),
      registerCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt word]
    have bound := p.inputBound
    omega
  by_cases inputFits : consumed + length ≤ call.place.source.size
  · have permitted : ¬RangeCheck.literalInput.refuses current.registers := by
      rw [inputRefuses]
      omega
    have sourcePC : sourceChecked.registers.pc = call.place.code + 96#64 := by
      rw [sourceGuard.pc, ite_eq_right permitted]
      rfl
    obtain ⟨outputChecked, second, outputGuard⟩ := replay_range .literalOutput entry sourcePosition.machine sourcePC
    have outputPosition := sourcePosition.after_range outputGuard
    have countOutput : outputChecked.registers.reg remainingReg = BitVec.ofNat 64 length :=
      (outputGuard.stable remainingReg (by decide)).trans countSource
    have outputRefuses : RangeCheck.literalOutput.refuses sourceChecked.registers ↔
        call.place.output.size < produced.size + length := by
      change (sourceChecked.registers.reg 15 - sourceChecked.registers.reg 16).toNat <
        (sourceChecked.registers.reg remainingReg).toNat ↔ _
      rw [sourcePosition.outputEnd, sourcePosition.output, distance_nat _ sourcePosition.outputBound
        (by have := entry.outputEnd; omega), countSource, BitVec.toNat_ofNat, Nat.mod_eq_of_lt word]
      have bound := sourcePosition.outputBound
      omega
    by_cases outputFits : produced.size + length ≤ call.place.output.size
    · have room : ¬RangeCheck.literalOutput.refuses sourceChecked.registers := by
        rw [outputRefuses]
        omega
      have outputPC : outputChecked.registers.pc = call.place.code + 104#64 := by
        rw [outputGuard.pc, ite_eq_right room]
        rfl
      obtain ⟨final, transfer, size, schedule, executed, result⟩ :=
        literal_copy entry outputPosition outputPC countOutput inputFits outputFits
      refine ⟨final, first ++ second ++ transfer, ?_, ?_, (sourceGuard.replay.append outputGuard.replay).append executed, ?_⟩
      · simp only [inputFits, outputFits, and_true, ite_true, List.length_append, sourceGuard.length, outputGuard.length, size]
        omega
      · rw [sourceGuard.schedule, outputGuard.schedule, schedule, literalSchedule,
          ite_eq_left inputFits, ite_eq_left outputFits, List.append_assoc]
      · rw [ite_eq_left (And.intro inputFits outputFits)]
        exact result
    · have refusals : RangeCheck.literalOutput.refuses sourceChecked.registers := by
        rw [outputRefuses]
        omega
      have outputPC : outputChecked.registers.pc = call.place.code + 298#64 := by
        rw [outputGuard.pc, ite_eq_left refusals]
      have denied : ¬(consumed + length ≤ call.place.source.size ∧ produced.size + length ≤ call.place.output.size) :=
        fun fits => outputFits fits.2
      refine ⟨outputChecked, first ++ second, ?_, ?_, sourceGuard.replay.append outputGuard.replay, ?_⟩
      · rw [ite_eq_right denied, List.length_append, sourceGuard.length, outputGuard.length]
        decide
      · rw [sourceGuard.schedule, outputGuard.schedule, literalSchedule, ite_eq_left inputFits,
          ite_eq_right outputFits, List.append_nil]
      · rw [ite_eq_right denied]
        exact ⟨outputPC, outputPosition.machine, outputPosition.abi⟩
  · have refusals : RangeCheck.literalInput.refuses current.registers := by
      rw [inputRefuses]
      omega
    have sourcePC : sourceChecked.registers.pc = call.place.code + 298#64 := by
      rw [sourceGuard.pc, ite_eq_left refusals]
    have denied : ¬(consumed + length ≤ call.place.source.size ∧ produced.size + length ≤ call.place.output.size) :=
      fun fits => inputFits fits.1
    refine ⟨sourceChecked, first, ?_, ?_, sourceGuard.replay, ?_⟩
    · rw [ite_eq_right denied, sourceGuard.length]
      decide
    · rw [sourceGuard.schedule, literalSchedule, ite_eq_right inputFits, List.append_nil]
    · rw [ite_eq_right denied]
      exact ⟨sourcePC, sourcePosition.machine, sourcePosition.abi⟩

end Snappy.UncompressBlock.RISCV64
