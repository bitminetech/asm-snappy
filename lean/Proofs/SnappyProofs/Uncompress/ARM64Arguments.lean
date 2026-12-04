import SnappyProofs.Uncompress.ARM64Prelude

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (savePair makeSpan preparedReader StackWritable)
open Snappy.FrameCompressSize.ARM64 (model_add_result)

theorem add_immediate (base : Addr) (s : State) (rd rn : Reg) (immediate : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD rd rn immediate false) s =
      (s.writeReg64 rd (s.readReg64 rn + immediate.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg, State.readReg64, model_add_result]

private theorem capture_output (base : Addr) (s : State) :
    (program base).evalInst (.logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0) s =
      (s.writeReg64 .x19 (s.readReg64 .x1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.readReg, State.writeReg, State.readReg64]

private theorem header_load (base : Addr) (s : State) (target : Reg) (offset : Addr)
    (readable : s.mem.canRead (s.readReg64 .x0 + offset) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false target (.Offset .x0 offset)) s =
      ((s.writeReg64 target (s.mem.read64 (s.readReg64 .x0 + offset))).advancePC) := by
  change s.mem.canRead (s.regs.read 0#5 + offset) 8 = true at readable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, State.readReg64, State.writeReg,
    Memory.readSized, MemWidth.bytes, readable]

private theorem payload_add (base : Addr) (s : State) :
    (program base).evalInst (.addSubShift .W64 .ADD .x9 .x0 .x9 .LSL 0) s =
      (s.writeReg64 .x9 (s.readReg64 .x0 + s.readReg64 .x9)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, model_add_result]

def readerArguments (s : State) : State :=
  ((s.writeReg64 .x0 (s.sp + 96#64)).advancePC.writeReg64 .x1 (s.sp + 112#64)).advancePC

def calledReader (base : Addr) (s : State) : State :=
  ((readerArguments (makeSpan s)).writeReg64 .lr (base + 60#64)).setPC (readerBase base)

set_option maxHeartbeats 4500000 in
theorem prepare_reader_shape {base : Addr} {view : WrapperAddresses} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 28#64)
    (offset : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (count : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true)
    (aligned : s.spAligned = true) (writable : StackWritable s.mem s.sp)
    (separate : StackCodeSeparate base s.sp) (frame : s.sp = view.frame)
    (header : s.readReg64 .x0 = view.input) :
    Shaped base view [7, 8, 9, 10, 11, 12, 13, 14] s (calledReader base s) ∧
      Loaded base (calledReader base s).mem := by
  let s1 := (s.writeReg64 .x19 (s.readReg64 .x1)).advancePC
  let s2 := (s1.writeReg64 .x9 (s1.mem.read64 (s1.readReg64 .x0 + 8#64))).advancePC
  let s3 := (s2.writeReg64 .x9 (s2.readReg64 .x0 + s2.readReg64 .x9)).advancePC
  let s4 := (s3.writeReg64 .x10 (s3.mem.read64 (s3.readReg64 .x0 + 16#64))).advancePC
  let s5 := (s4.setMem (savePair .x9 .x10 (s4.sp + 96#64) s4)).advancePC
  let s6 := (s5.writeReg64 .x0 (s5.sp + 96#64)).advancePC
  let s7 := (s6.writeReg64 .x1 (s6.sp + 112#64)).advancePC
  have at1 : s1.pc = base + 32#64 := by simp [s1, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have at2 : s2.pc = base + 36#64 := by simp [s2, State.advancePC, State.writeReg64, at1, BitVec.add_assoc]
  have at3 : s3.pc = base + 40#64 := by simp [s3, State.advancePC, State.writeReg64, at2, BitVec.add_assoc]
  have at4 : s4.pc = base + 44#64 := by simp [s4, State.advancePC, State.writeReg64, at3, BitVec.add_assoc]
  have at5 : s5.pc = base + 48#64 := by simp [s5, State.advancePC, State.setMem, at4, BitVec.add_assoc]
  have at6 : s6.pc = base + 52#64 := by simp [s6, State.advancePC, State.writeReg64, at5, BitVec.add_assoc]
  have at7 : s7.pc = base + 56#64 := by simp [s7, State.advancePC, State.writeReg64, at6, BitVec.add_assoc]
  have step1 := Shaped.one (view := view) ⟨7, by decide⟩ pc (by decide +kernel) image running (capture_output base s) (by simp [memoryOperands])
  have step2 := Shaped.one (view := view) ⟨8, by decide⟩ at1 (by decide +kernel) image running
    (header_load base s1 .x9 8 offset)
    (by intro op member; simp [memoryOperands] at member; subst op; exact header)
  have step3 := Shaped.one (view := view) ⟨9, by decide⟩ at2 (by decide +kernel) image running (payload_add base s2) (by simp [memoryOperands])
  have step4 := Shaped.one (view := view) ⟨10, by decide⟩ at3 (by decide +kernel) image running
    (header_load base s3 .x10 16 count)
    (by intro op member; simp [memoryOperands] at member; subst op; exact header)
  have granted : s.mem.canWrite (s.sp + 96#64 + 8#64) 8 = true := by
    rw [BitVec.add_assoc, show 96#64 + 8#64 = 104#64 by rfl]
    exact writable 104 (by decide)
  have step5 := Shaped.one (view := view) ⟨11, by decide⟩ at4 (by decide +kernel) image running
    (Snappy.GetUncompressedLength.ARM64.store_pair (program base) s4 .x9 .x10 96
      aligned (writable 96 (by decide)) granted)
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;> exact frame)
  have kept : Loaded base s5.mem := loaded_after_pair (s := s4) image separate 96 (by decide) .x9 .x10
  have step6 := Shaped.one (view := view) ⟨12, by decide⟩ at5 (by decide +kernel) kept running
    (add_immediate base s5 .x0 .sp 96) (by simp [memoryOperands])
  have step7 := Shaped.one (view := view) ⟨13, by decide⟩ at6 (by decide +kernel) kept running
    (add_immediate base s6 .x1 .sp 112) (by simp [memoryOperands])
  have branch : (program base).evalInst (.bl (-1928)) s7 =
      (s7.writeReg64 .lr (base + 60#64)).setPC (readerBase base) := by
    simp [Program.evalInst, execInstWithSvc, at7, readerBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have step8 := Shaped.one (view := view) ⟨14, by decide⟩ at7 (by decide +kernel) kept running branch (by simp [memoryOperands])
  have actual := step1.append (step2.append (step3.append (step4.append (step5.append
    (step6.append (step7.append step8))))))
  have layout : s5 = makeSpan s := by
    simp [makeSpan, savePair, s5, s4, s3, s2, s1, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, State.setMem, State.setPC,
      State.advancePC, BitVec.add_assoc]
    funext register
    by_cases same : register = 9#5 <;> simp [same]
  have ready : s7 = readerArguments (makeSpan s) := by
    rw [← layout]
    rfl
  change Shaped base view [7, 8, 9, 10, 11, 12, 13, 14] s
    ((s7.writeReg64 .lr (base + 60#64)).setPC (readerBase base)) at actual
  rw [ready] at actual
  refine ⟨actual, ?_⟩
  unfold calledReader
  rw [← ready]
  exact kept

theorem prepare_reader {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 28#64)
    (offset : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (count : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true)
    (aligned : s.spAligned = true) (writable : StackWritable s.mem s.sp)
    (separate : StackCodeSeparate base s.sp) :
    ∃ events, WrapperSteps base 8 events s (calledReader base s) ∧
      Loaded base (calledReader base s).mem := by
  obtain ⟨shaped, loaded⟩ := prepare_reader_shape (view := ⟨0, s.sp, s.readReg64 .x0, 0⟩)
    image running pc offset count aligned writable separate rfl rfl
  exact ⟨_, shaped, loaded⟩

end Snappy.Uncompress.ARM64
