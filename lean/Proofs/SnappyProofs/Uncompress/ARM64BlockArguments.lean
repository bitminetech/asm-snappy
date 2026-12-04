import SnappyProofs.Uncompress.ARM64Arguments
import SnappyProofs.Uncompress.ARM64Callees
import SnappyProofs.Uncompress.ARM64Capacity

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (pullPair restore_pair savePair store_pair StackReadable StackWritable)
open Snappy.FrameCompressSize.ARM64 (model_add_result)
open Snappy.UncompressBlock.ARM64 (subtract_word)

private def originalSpan (s : State) : State := pullPair (.gpr 2) (.gpr 3) 96 s
private def skipPreamble (s : State) : State :=
  (s.writeReg64 (.gpr 2) (s.readReg64 (.gpr 2) + s.readReg64 (.gpr 5))).advancePC
private def shrinkSpan (s : State) : State :=
  (s.writeReg64 (.gpr 3) (s.readReg64 (.gpr 3) - s.readReg64 (.gpr 5))).advancePC

private theorem skip_effect (base : Addr) (s : State) :
    (program base).evalInst (.addSubShift .W64 .ADD (.gpr 2) (.gpr 2) (.gpr 5) .LSL 0) s =
      skipPreamble s := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, model_add_result, skipPreamble]

private theorem shrink_effect (base : Addr) (s : State) :
    (program base).evalInst (.addSubShift .W64 .SUB (.gpr 3) (.gpr 3) (.gpr 5) .LSL 0) s =
      shrinkSpan s := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, subtract_word, shrinkSpan]

private def withInputSpan (s : State) : State :=
  (s.setMem (savePair (.gpr 2) (.gpr 3) (s.sp + 96#64) s)).advancePC

private def outputPayload (s : State) : State :=
  (s.writeReg64 (.gpr 7) (s.readReg64 .x19 + 24#64)).advancePC

private def withOutputSpan (s : State) : State :=
  (s.setMem (savePair (.gpr 7) (.gpr 4) (s.sp + 112#64) s)).advancePC

def preparedBlock (s : State) : State :=
  readerArguments (withOutputSpan (outputPayload (withInputSpan (shrinkSpan (skipPreamble (originalSpan s))))))

def calledBlock (base : Addr) (s : State) : State :=
  ((preparedBlock s).writeReg64 .lr (base + 124#64)).setPC (blockBase base)

set_option maxHeartbeats 4500000 in
theorem prepare_decoder_shape {base : Addr} {view : WrapperAddresses} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 88#64)
    (aligned : s.spAligned = true) (readable : StackReadable s.mem s.sp)
    (writable : StackWritable s.mem s.sp) (separate : StackCodeSeparate base s.sp) (frame : s.sp = view.frame) :
    Shaped base view [22, 23, 24, 25, 26, 27, 28, 29, 30] s (calledBlock base s) ∧
      Loaded base (calledBlock base s).mem := by
  let s1 := originalSpan s
  let s2 := skipPreamble s1
  let s3 := shrinkSpan s2
  let s4 := withInputSpan s3
  let s5 := outputPayload s4
  let s6 := withOutputSpan s5
  let s7 := (s6.writeReg64 .x0 (s6.sp + 96#64)).advancePC
  let s8 := (s7.writeReg64 .x1 (s7.sp + 112#64)).advancePC
  have at1 : s1.pc = base + 92#64 := by
    simp [s1, originalSpan, pullPair, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have at2 : s2.pc = base + 96#64 := by
    simp [s2, skipPreamble, State.advancePC, State.writeReg64, at1, BitVec.add_assoc]
  have at3 : s3.pc = base + 100#64 := by
    simp [s3, shrinkSpan, State.advancePC, State.writeReg64, at2, BitVec.add_assoc]
  have at4 : s4.pc = base + 104#64 := by
    simp [s4, withInputSpan, State.advancePC, State.setMem, at3, BitVec.add_assoc]
  have at5 : s5.pc = base + 108#64 := by
    simp [s5, outputPayload, State.advancePC, State.writeReg64, at4, BitVec.add_assoc]
  have at6 : s6.pc = base + 112#64 := by
    simp [s6, withOutputSpan, State.advancePC, State.setMem, at5, BitVec.add_assoc]
  have at7 : s7.pc = base + 116#64 := by
    simp [s7, State.advancePC, State.writeReg64, at6, BitVec.add_assoc]
  have at8 : s8.pc = base + 120#64 := by
    simp [s8, State.advancePC, State.writeReg64, at7, BitVec.add_assoc]
  have firstRead := readable 96 (by decide)
  have secondRead : s.mem.canRead (s.sp + 96#64 + 8#64) 8 = true := by
    rw [BitVec.add_assoc, show 96#64 + 8#64 = 104#64 by rfl]
    exact readable 104 (by decide)
  have step1 := Shaped.one (view := view) ⟨22, by decide⟩ pc (by decide +kernel) image running
    (restore_pair (program base) s (.gpr 2) (.gpr 3) 96 aligned firstRead secondRead)
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;> exact frame)
  have step2 := Shaped.one (view := view) ⟨23, by decide⟩ at1 (by decide +kernel) image running (skip_effect base s1) (by simp [memoryOperands])
  have step3 := Shaped.one (view := view) ⟨24, by decide⟩ at2 (by decide +kernel) image running (shrink_effect base s2) (by simp [memoryOperands])
  have firstWrite := writable 96 (by decide)
  have secondWrite : s.mem.canWrite (s.sp + 96#64 + 8#64) 8 = true := by
    rw [BitVec.add_assoc, show 96#64 + 8#64 = 104#64 by rfl]
    exact writable 104 (by decide)
  have step4 := Shaped.one (view := view) ⟨25, by decide⟩ at3 (by decide +kernel) image running
    (store_pair (program base) s3 (.gpr 2) (.gpr 3) 96 aligned firstWrite secondWrite)
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;> exact frame)
  have img1 : Loaded base s4.mem :=
    loaded_after_pair (s := s3) image separate 96 (by decide) (.gpr 2) (.gpr 3)
  have step5 := Shaped.one (view := view) ⟨26, by decide⟩ at4 (by decide +kernel) img1 running
    (add_immediate base s4 (.gpr 7) .x19 24) (by simp [memoryOperands])
  have mem3 : s3.mem = s.mem := rfl
  have thirdWrite : s5.mem.canWrite (s5.sp + 112#64) 8 = true := by
    change (savePair (.gpr 2) (.gpr 3) (s.sp + 96#64) s3).canWrite (s.sp + 112#64) 8 = true
    simpa only [savePair, SnappyProofs.ARM64Memory.write64_canWrite, mem3] using writable 112 (by decide)
  have fourthWrite : s5.mem.canWrite (s5.sp + 112#64 + 8#64) 8 = true := by
    change (savePair (.gpr 2) (.gpr 3) (s.sp + 96#64) s3).canWrite (s.sp + 112#64 + 8#64) 8 = true
    rw [BitVec.add_assoc, show 112#64 + 8#64 = 120#64 by rfl]
    simpa only [savePair, SnappyProofs.ARM64Memory.write64_canWrite, mem3] using writable 120 (by decide)
  have step6 := Shaped.one (view := view) ⟨27, by decide⟩ at5 (by decide +kernel) img1 running
    (store_pair (program base) s5 (.gpr 7) (.gpr 4) 112 aligned thirdWrite fourthWrite)
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;> exact frame)
  have img2 : Loaded base s6.mem :=
    loaded_after_pair (s := s5) img1 separate 112 (by decide) (.gpr 7) (.gpr 4)
  have step7 := Shaped.one (view := view) ⟨28, by decide⟩ at6 (by decide +kernel) img2 running
    (add_immediate base s6 .x0 .sp 96) (by simp [memoryOperands])
  have step8 := Shaped.one (view := view) ⟨29, by decide⟩ at7 (by decide +kernel) img2 running
    (add_immediate base s7 .x1 .sp 112) (by simp [memoryOperands])
  have branch : (program base).evalInst (.bl (-1896)) s8 =
      (s8.writeReg64 .lr (base + 124#64)).setPC (blockBase base) := by
    simp [Program.evalInst, execInstWithSvc, at8, blockBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have step9 := Shaped.one (view := view) ⟨30, by decide⟩ at8 (by decide +kernel) img2 running branch (by simp [memoryOperands])
  exact ⟨step1.append (step2.append (step3.append (step4.append (step5.append
    (step6.append (step7.append (step8.append step9))))))), img2⟩

theorem prepare_decoder {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 88#64)
    (aligned : s.spAligned = true) (readable : StackReadable s.mem s.sp)
    (writable : StackWritable s.mem s.sp) (separate : StackCodeSeparate base s.sp) :
    ∃ events, WrapperSteps base 9 events s (calledBlock base s) ∧ Loaded base (calledBlock base s).mem := by
  obtain ⟨shaped, loaded⟩ := prepare_decoder_shape (view := ⟨0, s.sp, 0, 0⟩)
    image running pc aligned readable writable separate rfl
  exact ⟨_, shaped, loaded⟩

def blockBaseWord (s : State) : Addr :=
  s.mem.read64 (s.sp + 96#64) + s.readReg64 (.gpr 5)

def blockCountWord (s : State) : Addr :=
  s.mem.read64 (s.sp + 104#64) - s.readReg64 (.gpr 5)

def decoderStores (s : State) : List (Nat × Addr) :=
  [(96, blockBaseWord s), (104, blockCountWord s),
    (112, s.readReg64 .x19 + 24#64), (120, s.readReg64 (.gpr 4))]

set_option maxHeartbeats 5000000 in
theorem calledBlock_mem (base : Addr) (s : State) :
    (calledBlock base s).mem = Snappy.GetUncompressedLength.ARM64.storeStack s.sp s.mem (decoderStores s) := by
  simp [calledBlock, preparedBlock, readerArguments, withOutputSpan, outputPayload, withInputSpan,
    shrinkSpan, skipPreamble, originalSpan, pullPair, savePair, decoderStores, blockBaseWord, blockCountWord,
    Snappy.GetUncompressedLength.ARM64.storeStack, State.writeReg64, State.readReg64, State.setMem, State.setPC,
    State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc]

set_option maxHeartbeats 4000000 in
theorem calledBlock_registers (base : Addr) (s : State) :
    (calledBlock base s).readReg64 .x0 = s.sp + 96#64 ∧
    (calledBlock base s).readReg64 .x1 = s.sp + 112#64 ∧
    (calledBlock base s).readReg64 .x19 = s.readReg64 .x19 ∧
    (calledBlock base s).readReg64 .lr = base + 124#64 ∧
    (calledBlock base s).sp = s.sp ∧
    (calledBlock base s).status = s.status := by
  simp [calledBlock, preparedBlock, readerArguments, withOutputSpan, outputPayload, withInputSpan,
    shrinkSpan, skipPreamble, originalSpan, pullPair, savePair, State.writeReg64, State.readReg64,
    State.setMem, State.setPC, State.advancePC, RegFile.read, RegFile.write]

open Snappy.GetUncompressedLength.ARM64 (stored_stack_word)

theorem decoder_stores_aligned (s : State) :
    ∀ row ∈ decoderStores s, row.1 < 128 ∧ row.1 % 8 = 0 := by
  intro row member
  simp only [decoderStores, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> dsimp only <;> decide

theorem span_layout (base : Addr) (s : State) :
    (calledBlock base s).mem.read64 (s.sp + 96#64) = blockBaseWord s ∧
    (calledBlock base s).mem.read64 (s.sp + 104#64) = blockCountWord s ∧
    (calledBlock base s).mem.read64 (s.sp + 112#64) = s.readReg64 .x19 + 24#64 ∧
    (calledBlock base s).mem.read64 (s.sp + 120#64) = s.readReg64 (.gpr 4) := by
  rw [calledBlock_mem]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [decoderStores] using stored_stack_word s.sp s.mem _ 96
      (by decide) (by decide) (decoder_stores_aligned s)
  · simpa [decoderStores] using stored_stack_word s.sp s.mem _ 104
      (by decide) (by decide) (decoder_stores_aligned s)
  · simpa [decoderStores] using stored_stack_word s.sp s.mem _ 112
      (by decide) (by decide) (decoder_stores_aligned s)
  · simpa [decoderStores] using stored_stack_word s.sp s.mem _ 120
      (by decide) (by decide) (decoder_stores_aligned s)

set_option maxHeartbeats 4200000 in
theorem block_register_file (base : Addr) (s : State) (index : BitVec 5) :
    (calledBlock base s).regs.read index =
      if index = 30#5 then base + 124#64 else
      if index = 1#5 then s.sp + 112#64 else
      if index = 0#5 then s.sp + 96#64 else
      if index = 7#5 then s.readReg64 .x19 + 24#64 else
      if index = 3#5 then blockCountWord s else
      if index = 2#5 then blockBaseWord s else s.regs.read index := by
  simp [calledBlock, preparedBlock, readerArguments, withOutputSpan, outputPayload, withInputSpan,
    shrinkSpan, skipPreamble, originalSpan, pullPair, savePair, State.writeReg64, State.readReg64,
    State.setMem, State.setPC, State.advancePC, RegFile.read, RegFile.write, blockCountWord, blockBaseWord]
  by_cases third : index = 3#5 <;> by_cases second : index = 2#5 <;> simp_all [BitVec.add_assoc]

set_option maxHeartbeats 2500000 in
theorem block_flags (base : Addr) (s : State) : (calledBlock base s).pstate = s.pstate := by
  rfl

end Snappy.Uncompress.ARM64
