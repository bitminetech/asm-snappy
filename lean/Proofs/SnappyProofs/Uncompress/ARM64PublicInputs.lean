import SnappyProofs.Uncompress.ARM64PublicResult
import SnappyProofs.Uncompress.ARM64TraceDescription

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (stackBase prelude frameState reservedState savePreserved
  saveSites SaveSite makeSpan prelude_placement)
open Snappy.UncompressBlock.ARM64 (subtract_word PublicEquivalent)

theorem public_reader_answer {left right : Invocation} (same : PublicEq left right) :
    readerAnswer left = readerAnswer right := by
  unfold readerAnswer
  rw [← Snappy.ReadLength.reference_take_five left.bytes.toList,
    ← Snappy.ReadLength.reference_take_five right.bytes.toList, same.preamble]

theorem public_reader_length {left right : Invocation} (same : PublicEq left right) :
    left.bytes.toList.length = right.bytes.toList.length := by
  simp only [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data, same.length]

theorem public_addresses {left right : Invocation} (same : PublicEq left right) :
    callerAddresses left = callerAddresses right := by
  unfold callerAddresses frameRegion stackBase
  rw [same.stack, same.inputHeader, same.output]

theorem public_read_call {left right : Invocation} (same : PublicEq left right) :
    Snappy.ReadLength.ARM64.publicEq (readerStart left) (readerStart right) := by
  have shape := public_addresses same
  have frame : (frameRegion left).base = (frameRegion right).base := congrArg WrapperAddresses.frame shape
  have span : readerSpan left = readerSpan right := by unfold readerSpan; rw [frame]
  have result : readerResult left = readerResult right := by unfold readerResult; rw [frame]
  have code : readerBase left.cpu.pc = readerBase right.cpu.pc := congrArg readerBase same.code
  have stack : (readerStart left).cpu.sp = (readerStart right).cpu.sp := by
    exact frame
  have link : (readerStart left).cpu.readReg64 .lr = (readerStart right).cpu.readReg64 .lr := by
    change left.cpu.pc + 60#64 = right.cpu.pc + 60#64
    rw [same.code]
  exact ⟨code, span, same.input, result, public_reader_length same, same.preamble, stack, link⟩

theorem public_reader_run (verified : CalleeProofs) {l r : Invocation} {lf rf : ReaderState} {lc rc : Nat}
    {lw rw : List Access} {lr rr : List ReaderEvent}
    (le : Entry l) (re : Entry r) (same : PublicEq l r)
    (left : ReadTransition l lf lc lw lr) (right : ReadTransition r rf rc rw rr) : lc = rc ∧ lr = rr :=
  verified.reader.publicTrace (reader_entry le) (reader_entry re)
    (public_read_call same) left.executed right.executed

private theorem prelude_file (s : State) : (prelude s).regs = s.regs.write 29 (stackBase s) := by
  rfl

set_option maxHeartbeats 4200000 in
theorem reader_file {s : Invocation} (entry : Entry s) (index : BitVec 5) :
    (readerStart s).cpu.regs.read index =
      if index = 30#5 then s.cpu.pc + 60#64 else
      if index = 1#5 then (frameRegion s).base + 112#64 else
      if index = 0#5 then (frameRegion s).base + 96#64 else
      if index = 10#5 then BitVec.ofNat 64 s.bytes.size else
      if index = 9#5 then s.input.base else
      if index = 19#5 then s.outputBase else
      if index = 29#5 then (frameRegion s).base else s.cpu.regs.read index := by
  let ready := prelude s.cpu
  have registers : ready.regs = s.cpu.regs.write 29 (stackBase s.cpu) := prelude_file s.cpu
  obtain ⟨stack, _, _, x0, x1⟩ := prelude_placement s.cpu
  have origin := x0.trans entry.inputPointer
  have dest := x1.trans entry.outputPointer
  have inHeaderValid := entry.valid (inputHeaderRegion s) (by simp [immutableRegions])
  have stackValid := entry.valid (frameRegion s) (by simp)
  have apart := entry.stackSeparate (inputHeaderRegion s) (by simp [immutableRegions])
  have immOffset : ready.mem.read64 (s.inputHeader + 8#64) = s.cpu.mem.read64 (s.inputHeader + 8#64) :=
    prelude_changes.outside_word (other := inputHeaderRegion s) stackValid inHeaderValid apart
      (offset := 8) (by change 16 ≤ 24; decide)
  have immCount : ready.mem.read64 (s.inputHeader + 16#64) = s.cpu.mem.read64 (s.inputHeader + 16#64) :=
    prelude_changes.outside_word (other := inputHeaderRegion s) stackValid inHeaderValid apart
      (offset := 16) (by change 24 ≤ 24; decide)
  have count : ready.mem.read64 (s.inputHeader + 16#64) = BitVec.ofNat 64 s.bytes.size := by
    rw [immCount, ← entry.count, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have payload : ready.readReg64 .x0 + ready.mem.read64 (ready.readReg64 .x0 + 8#64) = s.input.base := by
    rw [origin, immOffset, entry.payload]
  have size : ready.mem.read64 (ready.readReg64 .x0 + 16#64) = BitVec.ofNat 64 s.bytes.size := by rw [origin, count]
  have model : (readerStart s).cpu.regs.read index =
      ((((((ready.regs.write 19 (ready.readReg64 .x1)).write 9
        (ready.readReg64 .x0 + ready.mem.read64 (ready.readReg64 .x0 + 8#64))).write 10
        (ready.mem.read64 (ready.readReg64 .x0 + 16#64))).write 0 (ready.sp + 96#64)).write 1
        (ready.sp + 112#64)).write 30 (s.cpu.pc + 60#64)).read index := by
    rfl
  rw [model, payload, size, dest, registers]
  have whereFrame : ready.sp = (frameRegion s).base := stack
  rw [whereFrame]
  simp [RegFile.read, RegFile.write, frameRegion]

theorem reader_kept_file {s : Invocation} {finish : ReaderState} (index : BitVec 5)
    (keep : 8 < index.toNat)
    (abi : Snappy.ReadLength.ARM64.callABI (readerStart s) finish) :
    finish.cpu.regs.read index = (readerStart s).cpu.regs.read index := by
  have kept := congrArg (fun cpu => cpu.regs.read index) abi.1
  simpa [Snappy.ReadLength.ARM64.callerFrame, RegFile.read, Nat.not_le.mpr keep] using kept

set_option maxHeartbeats 3200000 in
theorem guard_register_file (base : Addr) (s : State) (index : BitVec 5) :
    (lengthCheck base s).regs.read index =
      if index = 6#5 then s.mem.read64 (s.readReg64 .x19) - 24#64 else
      if index = 5#5 then s.mem.read64 (s.sp + 120#64) else
      if index = 4#5 then s.mem.read64 (s.sp + 112#64) else s.regs.read index := by
  have sub := subtract_word (s.mem.read64 (s.regs.regs 19#5)) 24#64
  change (AddWithCarry64 (s.mem.read64 (s.regs.regs 19#5)) 18446744073709551591#64 true).fst = _ at sub
  by_cases six : index = 6#5 <;> simp [lengthCheck, fixedCheck, checksStart, afterReader, readCapacity, readLocalLength,
    Snappy.GetUncompressedLength.ARM64.pullPair, fixedResult, lengthResult, after_fixed_header,
    after_compare_length, compare, State.writeReg64, State.readReg64, State.setPC, State.setPState,
    State.advancePC, RegFile.write, RegFile.read, sub, six, BitVec.add_assoc]

theorem guard_flags (base : Addr) (s : State) :
    (lengthCheck base s).pstate =
      (AddWithCarry64 (s.mem.read64 (s.readReg64 .x19) - 24#64)
        (~~~(s.mem.read64 (s.sp + 112#64))) true).2 := by
  have sub := subtract_word (s.mem.read64 (s.regs.regs 19#5)) 24#64
  change (AddWithCarry64 (s.mem.read64 (s.regs.regs 19#5)) 18446744073709551591#64 true).fst = _ at sub
  simp [lengthCheck, fixedCheck, checksStart, afterReader, readCapacity, readLocalLength,
    Snappy.GetUncompressedLength.ARM64.pullPair, fixedResult, lengthResult, after_fixed_header,
    after_compare_length, compare, State.writeReg64, State.readReg64, State.setPC, State.setPState,
    State.advancePC, RegFile.write, RegFile.read, sub]

theorem reader_capacity_word {s : Invocation} {finish : ReaderState} (entry : Entry s)
    (reference : Snappy.ReadLength.ARM64.callReference (readerStart s) finish) :
    finish.cpu.mem.read64 s.outputBase = BitVec.ofNat 64 s.capacity := by
  have effect := reader_result_changes reference
  have old := effect.outside_word (other := outputRegion s) (offset := 0)
    (entry.valid _ (by simp)) (entry.valid _ (by simp)) (entry.stackSeparate _ (by simp))
    entry.physicalOutputAtLeastWord
  rw [show finish.cpu.mem.read64 s.outputBase = s.cpu.mem.read64 s.outputBase from by
    simpa [outputRegion] using old, ← entry.capacityWord, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Snappy.Uncompress.ARM64
