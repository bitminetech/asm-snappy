import SnappyModels.ReadLengthARM64Trace
import SnappyModels.ReadLengthARM64
import SnappyProofs.ReadLength.ARM64Decode

namespace Snappy.ReadLength.ARM64

open Arm64

theorem stepAt {base : Addr} {s : State} {index : Fin Image.arm64Words.length}
    {inst : Instr}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (decoded : decode Image.arm64Words[index] = some inst) :
    Retirement base (observedSite base index.val s) s ((program base).evalInst inst s) := by
  obtain ⟨aligned, executable, bytes⟩ := loaded index
  have fetch : (program base).fetchMem s.mem s.pc = some inst := by
    rw [pc]
    change (if (base + BitVec.ofNat 64 (4 * index.val)).toNat % 4 ≠ 0 then none
      else if !(s.mem.canExec (base + BitVec.ofNat 64 (4 * index.val)) 4) then none
      else decode (s.mem.read32 (base + BitVec.ofNat 64 (4 * index.val)))) = some inst
    rw [ite_eq_right (not_not_intro aligned)]
    simpa only [executable, Bool.not_true, Bool.false_eq_true, ite_false, bytes] using decoded
  exact ⟨.exec running fetch, index, inst, pc, fetch, decoded, rfl, rfl⟩

private def descriptorLoad : Instr := .ldp .W64 false .x2 .x3 (.Offset .x0 0)

private def clear (r : Reg) : Instr := .moveWide .W64 .MOVZ r 0 0

private def loadDescriptor (s : State) : State :=
  ((s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).writeReg64
    .x3 (s.mem.read64 (s.readReg64 .x0 + 8#64))).advancePC

private def clearReg (r : Reg) (s : State) : State := (s.writeReg64 r 0).advancePC

def enter (s : State) : State :=
  clearReg .x6 (clearReg .x5 (clearReg .x4 (loadDescriptor s)))

private theorem evalDescriptor (base : Addr) (s : State)
    (first : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (second : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true) :
    (program base).evalInst descriptorLoad s = loadDescriptor s := by
  simp [Program.evalInst, descriptorLoad, Arm64.execInstWithSvc,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Reg.x0,
    Arm64.evalAddrMode, Arm64.MemWidth.bytes, loadDescriptor, first, second,
    Arm64.Memory.readSized, Arm64.State.writeReg]

/-- The first four instructions load the ABI descriptor and initialise the loop
registers without touching writable memory. -/
theorem enter_steps {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base)
    (first : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (second : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true) :
    Path base (prologue base s.sp (s.readReg64 .x0)) s (enter s) := by
  have ls := stepAt (index := ⟨0, by decide⟩) (inst := descriptorLoad) loaded running
    (by simpa using pc) (by decide +kernel)
  rw [evalDescriptor base s first second] at ls
  have c4 : Retirement base (observedSite base 1 (loadDescriptor s)) (loadDescriptor s) (clearReg .x4 (loadDescriptor s)) :=
    stepAt (index := ⟨1, by decide⟩) (inst := clear .x4) loaded running
      (by simp [loadDescriptor, State.advancePC, State.writeReg64, pc]) (by decide +kernel)
  have c5 : Retirement base (observedSite base 2 (clearReg .x4 (loadDescriptor s))) (clearReg .x4 (loadDescriptor s))
      (clearReg .x5 (clearReg .x4 (loadDescriptor s))) :=
    stepAt (index := ⟨2, by decide⟩) (inst := clear .x5) loaded running
      (by simp [clearReg, loadDescriptor, State.advancePC, State.writeReg64, pc, BitVec.add_assoc])
      (by decide +kernel)
  have c6 : Retirement base (observedSite base 3 (clearReg .x5 (clearReg .x4 (loadDescriptor s)))) (clearReg .x5 (clearReg .x4 (loadDescriptor s))) (enter s) :=
    stepAt (index := ⟨3, by decide⟩) (inst := clear .x6) loaded running
      (by simp [clearReg, loadDescriptor, State.advancePC, State.writeReg64, pc, BitVec.add_assoc])
      (by decide +kernel)
  exact .step ls (.step c4 (.step c5 (.step c6 (.refl _))))

private def cmpCount : Instr := .addSubShift .W64 .SUBS .xzr .x6 .x3 .LSL 0

private def branchCorrupt : Instr := .bCond .CS 0x44#64

private def setCorrupt : Instr := .moveWide .W64 .MOVZ .x0 2 0

private def returnLink : Instr := .ret .lr

private def compareAtEntry (base : Addr) (s : State) : State :=
  (program base).evalInst cmpCount (enter s)

/-- A 64-bit subtraction sets carry precisely when no unsigned borrow is
needed. The loop uses this flag to compare the offset and span length. -/
theorem compare_carry (x y : Addr) :
    (evalAddSub .W64 .SUBS x y none).2.get!.c = decide (y.toNat ≤ x.toNat) := by
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = _
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65),
    BitVec.toNat_not, Nat.add_mod_mod, BitVec.toNat_ofNat]
  have xlt := x.isLt
  have ylt := y.isLt
  have bound : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) < 2 ^ 65 := by omega
  rw [Nat.mod_eq_of_lt bound]
  by_cases h : y.toNat ≤ x.toNat
  · have c : 2 ^ (65 - 1) ≤ 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by omega
    rw [decide_eq_true c, decide_eq_true h]
  · have c : ¬2 ^ (65 - 1) ≤ 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by omega
    rw [decide_eq_false c, decide_eq_false h]

private theorem entry_compare_carry {base : Addr} {s : State}
    (empty : s.mem.read64 (s.readReg64 .x0 + 8#64) = 0) :
    (compareAtEntry base s).pstate.c = true := by
  change (evalAddSub .W64 .SUBS 0
    (shiftVal .W64 (s.mem.read64 (s.readReg64 .x0 + 8#64)) .LSL 0)
    none).2.get!.c = true
  rw [empty]
  decide +kernel

/-- The actual ARM64 instructions return CORRUPT for an empty span, preserve
memory and SP, and return to the link address. -/
theorem empty_steps {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base)
    (first : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (second : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (empty : s.mem.read64 (s.readReg64 .x0 + 8#64) = 0) :
    ∃ final, Steps (program base) s final ∧ final.readReg64 .x0 = 2 ∧
      final.mem = s.mem ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.status = .Running := by
  have entered := (enter_steps loaded running pc first second).machine
  have pcLoop : (enter s).pc = base + 16#64 := by
    simp [enter, clearReg, loadDescriptor, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  let compared := compareAtEntry base s
  have comparedStep : Step (program base) (enter s) compared :=
    (stepAt (s := (enter s)) (index := ⟨4, by decide⟩) (inst := cmpCount) loaded running pcLoop (by decide +kernel)).actual
  have comparedPC : compared.pc = base + 20#64 := by
    change (enter s).pc + 4#64 = _
    rw [pcLoop, BitVec.add_assoc]
    rfl
  let exit := compared.setPC (base + 88#64)
  have branchEval : (program base).evalInst branchCorrupt compared = exit := by
    change (if compared.pstate.c then compared.setPC (compared.pc + 0x44#64)
      else compared.advancePC) = _
    rw [entry_compare_carry empty, ite_eq_left rfl, comparedPC, BitVec.add_assoc]
    rfl
  have branchStep : Step (program base) compared exit := by
    rw [← branchEval]
    exact (stepAt (s := compared) (index := ⟨5, by decide⟩) (inst := branchCorrupt) loaded running comparedPC (by decide +kernel)).actual
  let marked := (exit.writeReg64 .x0 2).advancePC
  have markStep : Step (program base) exit marked :=
    (stepAt (s := exit) (index := ⟨22, by decide⟩) (inst := setCorrupt) loaded running rfl (by decide +kernel)).actual
  have markedPC : marked.pc = base + 92#64 := by
    change base + 88#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  let returned := marked.setPC (marked.readReg64 .lr)
  have retStep : Step (program base) marked returned :=
    (stepAt (s := marked) (index := ⟨23, by decide⟩) (inst := returnLink) loaded running markedPC (by decide +kernel)).actual
  have compose {start middle finish : State} (head : Steps (program base) start middle)
      (tail : Steps (program base) middle finish) : Steps (program base) start finish := by
    induction head with
    | refl => exact tail
    | step step _ ih => exact .step step (ih tail)
  refine ⟨returned, compose entered (.step comparedStep (.step branchStep (.step markStep
    (.step retStep (.refl _))))), rfl, rfl, rfl, rfl, running⟩

private def loadByte : Instr := .ldr .W32 .B8 false .x7 (.RegOffset .x2 .x6 .UXTX 0)

def byteAddress (s : State) : Addr := s.readReg64 .x2 + s.readReg64 .x6

def readByte (s : State) : State :=
  (s.writeReg .W32 .x7 ((s.mem.read8 (byteAddress s)).zeroExtend 64)).advancePC

/-- The only loop data load reads a single byte from the span base plus
the current offset, and leaves memory unchanged. -/
theorem read_byte_step {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 24#64)
    (valid : s.mem.canRead (byteAddress s) 1 = true) :
    Retirement base (observedSite base 6 s) s (readByte s) := by
  have step := stepAt (index := ⟨6, by decide⟩) (inst := loadByte) loaded running pc (by decide +kernel)
  have permission : s.mem.canRead (s.readReg64 (.gpr 2#5) + s.readReg64 .x6) 1 = true := valid
  have evaluated : (program base).evalInst loadByte s = readByte s := by
    simp [Program.evalInst, loadByte, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, Reg.x2, evalAddrMode, MemWidth.bytes, extendVal, readByte, byteAddress,
      permission, Memory.readSized]
  rwa [evaluated] at step

private def storeLength : Instr := .stp .W64 .x4 .x6 (.Offset .x1 0)

def writeLength (s : State) : State :=
  let address := s.readReg64 .x1
  let mem := (s.mem.write64 address (s.readReg64 .x4)).write64 (address + 8#64) (s.readReg64 .x6)
  (s.setMem mem).advancePC

/-- The successful ARM64 path publishes its value and count in the two
adjacent words of the Length record. -/
theorem write_length_step {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 76#64)
    (value : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (count : s.mem.canWrite (s.readReg64 .x1 + 8#64) 8 = true) :
    Retirement base (observedSite base 19 s) s (writeLength s) := by
  have step := stepAt (index := ⟨19, by decide⟩) (inst := storeLength) loaded running pc
    (by decide +kernel)
  have evaluated : (program base).evalInst storeLength s = writeLength s := by
    simp [Program.evalInst, storeLength, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, Reg.x1, evalAddrMode, MemWidth.bytes, writeLength, value, count,
      Memory.writeSized]
  rwa [evaluated] at step

theorem span_guard_frame_steps {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 16#64) :
    ∃ after, Path base (sites base s.sp [4, 5]) s after ∧ after.mem = s.mem ∧
      after.status = .Running ∧ (∀ r, after.readReg64 r = s.readReg64 r) ∧
      after.pc = (if (s.readReg64 .x6).toNat < (s.readReg64 .x3).toNat
        then base + 24#64 else base + 88#64) := by
  let compared := (program base).evalInst cmpCount s
  have comparedStep : Retirement base (observedSite base 4 s) s compared :=
    stepAt (index := ⟨4, by decide⟩) (inst := cmpCount) loaded running pc (by decide +kernel)
  have comparedPC : compared.pc = base + 20#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let after := (program base).evalInst branchCorrupt compared
  have branchStep : Retirement base (observedSite base 5 compared) compared after :=
    stepAt (index := ⟨5, by decide⟩) (inst := branchCorrupt) loaded running
      comparedPC (by decide +kernel)
  have carry : compared.pstate.c = decide ((s.readReg64 .x3).toNat ≤ (s.readReg64 .x6).toNat) := by
    change (evalAddSub .W64 .SUBS (s.readReg64 .x6)
      (shiftVal .W64 (s.readReg64 .x3) .LSL 0) none).2.get!.c = _
    rw [compare_carry]
    simp [shiftVal, shift64]
  refine ⟨after, .step comparedStep (.step branchStep (.refl _)), ?_, ?_, ?_, ?_⟩
  · change (if compared.pstate.c then compared.setPC (compared.pc + 0x44#64)
      else compared.advancePC).mem = _
    split <;> rfl
  · change (if compared.pstate.c then compared.setPC (compared.pc + 0x44#64)
      else compared.advancePC).status = _
    split <;> exact running
  · intro r
    change (if compared.pstate.c then compared.setPC (compared.pc + 0x44#64)
      else compared.advancePC).readReg64 r = _
    cases r <;> split <;> rfl
  · change (if compared.pstate.c then compared.setPC (compared.pc + 0x44#64)
      else compared.advancePC).pc = _
    rw [carry]
    by_cases span : (s.readReg64 .x6).toNat < (s.readReg64 .x3).toNat
    · have noCarry : ¬(s.readReg64 .x3).toNat ≤ (s.readReg64 .x6).toNat := by omega
      simp only [decide_eq_false noCarry, Bool.false_eq_true, ite_false, ite_eq_left span]
      change compared.pc + 4#64 = _
      rw [comparedPC, BitVec.add_assoc]
      rfl
    · have yesCarry : (s.readReg64 .x3).toNat ≤ (s.readReg64 .x6).toNat := by omega
      simp only [decide_eq_true yesCarry, ite_eq_right span]
      change compared.pc + 0x44#64 = _
      rw [comparedPC, BitVec.add_assoc]
      rfl

/-- Before any header-byte access, the unsigned comparison checks that the
offset is strictly inside the span. The two instructions preserve memory. -/
theorem bound_guard_steps {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 16#64) :
    ∃ after, Path base (sites base s.sp [4, 5]) s after ∧ after.mem = s.mem ∧
      after.status = .Running ∧ after.readReg64 .x2 = s.readReg64 .x2 ∧
      after.readReg64 .x6 = s.readReg64 .x6 ∧
      after.pc = (if (s.readReg64 .x6).toNat < (s.readReg64 .x3).toNat
        then base + 24#64 else base + 88#64) := by
  obtain ⟨after, stepped, memory, live, registers, branch⟩ :=
    span_guard_frame_steps loaded running pc
  exact ⟨after, stepped, memory, live, registers .x2, registers .x6, branch⟩


theorem enter_pc {base : Addr} {s : State} (pc : s.pc = base) :
    (enter s).pc = base + 16#64 := by
  simp [enter, clearReg, loadDescriptor, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]

end Snappy.ReadLength.ARM64
