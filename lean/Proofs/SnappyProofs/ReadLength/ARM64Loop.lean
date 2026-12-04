import SnappyProofs.ReadLength
import SnappyProofs.ReadLength.ARM64Prefix

namespace Snappy.ReadLength.ARM64

open Arm64

private def addOffset : Instr := .addSubImm .W64 .ADD .x6 .x6 1 false
private def cmpImm (r : Reg) (n : BitVec 12) : Instr :=
  .addSubImm .W64 .SUBS .xzr r n false

private theorem compare_zero (x y : Addr) :
    (evalAddSub .W64 .SUBS x y none).2.get!.z = (x == y) := by
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 == 0#64) = _
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat]
  have xlt := x.isLt
  have ylt := y.isLt
  have d : (2 ^ 64 - 1 - y.toNat) % 2 ^ 65 = 2 ^ 64 - 1 - y.toNat :=
    Nat.mod_eq_of_lt (by omega)
  have e : x.toNat % 2 ^ 65 = x.toNat := Nat.mod_eq_of_lt (by omega)
  rw [d, e, Nat.add_mod_mod, Nat.mod_mod_of_dvd _ (by decide : (2 ^ 64) ∣ (2 ^ 65))]
  omega

/-- Scalar arithmetic written without changing flags. -/
private def advanceRegister (s : State) (r : Reg) (value : Addr) : State :=
  (s.writeReg64 r value).advancePC

private theorem eval_add_imm (base : Addr) (s : State) (r : Reg) (n : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD r r n false) s =
      advanceRegister s r (s.readReg64 r + n.zeroExtend 64) := by
  change (s.writeReg64 r
    ((0#65 + ((n.zeroExtend 64).zeroExtend 65 + (s.readReg64 r).zeroExtend 65)).truncate 64)).advancePC = _
  simp [advanceRegister, BitVec.setWidth_add, BitVec.add_comm]

/-- From the instruction after the byte load, increment the consumed-byte counter.
The fifth byte must fit in the last four payload bits. -/
theorem fifth_guard_steps {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 28#64) :
    ∃ after, Path base (if s.readReg64 .x5 = 28#64 then
             sites base s.sp [7, 8, 9, 10, 11] else sites base s.sp [7, 8, 9]) s after ∧ after.mem = s.mem ∧
      after.status = .Running ∧ after.readReg64 .x1 = s.readReg64 .x1 ∧
      after.readReg64 .x2 = s.readReg64 .x2 ∧ after.readReg64 .x3 = s.readReg64 .x3 ∧
      after.readReg64 .x4 = s.readReg64 .x4 ∧ after.readReg64 .x5 = s.readReg64 .x5 ∧
      after.readReg64 .x6 = s.readReg64 .x6 + 1#64 ∧
      after.readReg64 .x7 = s.readReg64 .x7 ∧ after.sp = s.sp ∧
      after.readReg64 .lr = s.readReg64 .lr ∧
      after.pc = (if s.readReg64 .x5 = 28#64 ∧ 16 ≤ (s.readReg64 .x7).toNat
        then base + 88#64 else base + 48#64) := by
  let bumped := advanceRegister s .x6 (s.readReg64 .x6 + 1#64)
  have bump : Retirement base (observedSite base 7 s) s bumped := by
    have step := stepAt (index := ⟨7, by decide⟩) (inst := addOffset) loaded running pc (by decide +kernel)
    change Retirement base (observedSite base 7 s) s ((program base).evalInst (.addSubImm .W64 .ADD .x6 .x6 1 false) s) at step
    rw [eval_add_imm] at step
    exact step
  have bumpedPC : bumped.pc = base + 32#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let compared := (bumped.setPState (evalAddSub .W64 .SUBS (s.readReg64 .x5) 28#64
    none).2.get!).advancePC
  have cmp : Retirement base (observedSite base 8 bumped) bumped compared :=
    stepAt (index := ⟨8, by decide⟩) (inst := cmpImm .x5 28) loaded running bumpedPC (by decide +kernel)
  have comparedPC : compared.pc = base + 36#64 := by
    change bumped.pc + 4#64 = _
    rw [bumpedPC, BitVec.add_assoc]
    rfl
  have zero : compared.pstate.z = (s.readReg64 .x5 == 28#64) := compare_zero _ _
  by_cases fifth : s.readReg64 .x5 = 28#64
  · let next := compared.setPC (base + 40#64)
    have branch : Retirement base (observedSite base 9 compared) compared next := by
      have step := stepAt (s := compared) (index := ⟨9, by decide⟩) (inst := .bCond .NE 12) loaded running comparedPC (by decide +kernel)
      change Retirement base (observedSite base 9 compared) compared
        (if !compared.pstate.z then compared.setPC (compared.pc + 12#64) else compared.advancePC) at step
      have flag : compared.pstate.z = true := by simp [zero, fifth]
      rw [flag] at step
      have eq : compared.advancePC = next := by
        unfold next
        change compared.setPC (compared.pc + 4#64) = _
        rw [comparedPC, BitVec.add_assoc]
        rfl
      exact eq ▸ step
    let checked := (next.setPState (evalAddSub .W64 .SUBS (s.readReg64 .x7) 16#64
      none).2.get!).advancePC
    have check : Retirement base (observedSite base 10 next) next checked :=
      stepAt (index := ⟨10, by decide⟩) (inst := cmpImm .x7 16) loaded running rfl (by decide +kernel)
    have checkedPC : checked.pc = base + 44#64 := by
      change base + 40#64 + 4#64 = _
      rw [BitVec.add_assoc]
      rfl
    have flag : checked.pstate.c = decide (16 ≤ (s.readReg64 .x7).toNat) :=
      compare_carry _ _
    let after := (program base).evalInst (.bCond .CS 44) checked
    have endStep : Retirement base (observedSite base 11 checked) checked after :=
      stepAt (index := ⟨11, by decide⟩) (inst := .bCond .CS 44) loaded running checkedPC (by decide +kernel)
    refine ⟨after, ?_, ?_⟩
    · rw [ite_eq_left fifth]
      exact .step bump (.step cmp (.step branch (.step check (.step endStep (.refl _)))))
    have stateEq : after = checked.setPC (if 16 ≤ (s.readReg64 .x7).toNat then base + 88#64 else base + 48#64) := by
      change (if checked.pstate.c then checked.setPC (checked.pc + 44#64) else checked.advancePC) = _
      rw [flag]
      by_cases overflow : 16 ≤ (s.readReg64 .x7).toNat
      · rw [decide_eq_true overflow, ite_eq_left overflow, ite_eq_left rfl, checkedPC, BitVec.add_assoc]
        rfl
      · rw [decide_eq_false overflow, ite_eq_right overflow, ite_eq_right (by decide : ¬false = true)]
        change checked.setPC (checked.pc + 4#64) = _
        rw [checkedPC, BitVec.add_assoc]
        rfl
    rw [stateEq]
    refine ⟨rfl, running, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp [State.setPC, fifth]
  · let after := compared.setPC (base + 48#64)
    have branch : Retirement base (observedSite base 9 compared) compared after := by
      have step := stepAt (s := compared) (index := ⟨9, by decide⟩) (inst := .bCond .NE 12) loaded running comparedPC (by decide +kernel)
      change Retirement base (observedSite base 9 compared) compared
        (if !compared.pstate.z then compared.setPC (compared.pc + 12#64) else compared.advancePC) at step
      rw [zero, show (s.readReg64 .x5 == 28#64) = false by simp [fifth]] at step
      change Retirement base (observedSite base 9 compared) compared (compared.setPC (compared.pc + 12#64)) at step
      rw [comparedPC, BitVec.add_assoc] at step
      exact step
    refine ⟨after, ?_, rfl, running,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · rw [ite_eq_right fifth]
      exact .step bump (.step cmp (.step branch (.refl _)))
    · simp [after, State.setPC, fifth]

/-- The three fetched accumulation instructions mask, shift, and combine
the new seven-bit group. -/
theorem accumulate_steps {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 48#64)
    (shift : (s.readReg64 .x5).toNat < 64) :
    ∃ after, Path base (sites base s.sp [12, 13, 14]) s after ∧ after.mem = s.mem ∧
      after.status = .Running ∧ after.readReg64 .x1 = s.readReg64 .x1 ∧
      after.readReg64 .x2 = s.readReg64 .x2 ∧ after.readReg64 .x3 = s.readReg64 .x3 ∧
      after.readReg64 .x5 = s.readReg64 .x5 ∧ after.readReg64 .x6 = s.readReg64 .x6 ∧
      after.readReg64 .x7 = s.readReg64 .x7 ∧ after.sp = s.sp ∧
      after.readReg64 .lr = s.readReg64 .lr ∧ after.pc = base + 60#64 ∧
      after.readReg64 .x4 = (s.readReg64 .x4 |||
        ((s.readReg64 .x7 &&& 0x7f#64) <<< (s.readReg64 .x5).toNat)) := by
  let payload := s.readReg64 .x7 &&& 0x7f#64
  let masked := advanceRegister s .x8 payload
  have mask : Retirement base (observedSite base 12 s) s masked :=
    stepAt (index := ⟨12, by decide⟩) (inst := .logicalImm .W64 .AND .x8 .x7 127)
      loaded running pc (by decide +kernel)
  have maskedPC : masked.pc = base + 52#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let shifted := advanceRegister masked .x8 (payload <<< (s.readReg64 .x5).toNat)
  have shl : Retirement base (observedSite base 13 masked) masked shifted := by
    have step := stepAt (s := masked) (index := ⟨13, by decide⟩) (inst := .dataProc2 .W64 .LSLV .x8 .x8 .x5)
      loaded running maskedPC (by decide +kernel)
    change Retirement base (observedSite base 13 masked) masked (advanceRegister masked .x8
      (payload <<< ((s.readReg64 .x5).toNat % 64))) at step
    rw [Nat.mod_eq_of_lt shift] at step
    exact step
  have shiftedPC : shifted.pc = base + 56#64 := by
    change masked.pc + 4#64 = _
    rw [maskedPC, BitVec.add_assoc]
    rfl
  let after := advanceRegister shifted .x4 (s.readReg64 .x4 |||
    (payload <<< (s.readReg64 .x5).toNat))
  have combine : Retirement base (observedSite base 14 shifted) shifted after := by
    have step := stepAt (s := shifted) (index := ⟨14, by decide⟩) (inst := .logicalShift .W64 .ORR .x4 .x4 .x8 .LSL 0)
      loaded running shiftedPC (by decide +kernel)
    change Retirement base (observedSite base 14 shifted) shifted (advanceRegister shifted .x4 (s.readReg64 .x4 |||
      ((payload <<< (s.readReg64 .x5).toNat) <<< 0))) at step
    simpa only [BitVec.shiftLeft_zero] using step
  refine ⟨after, .step mask (.step shl (.step combine (.refl _))), rfl, running,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  change shifted.pc + 4#64 = _
  rw [shiftedPC, BitVec.add_assoc]
  rfl

/-- A terminating header group branches to the output store. A continuation
advances the shift by seven and jumps back to the span guard. -/
theorem continuation_steps {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 60#64) :
    ∃ after, Path base (if (s.readReg64 .x7).toNat < 128 then
        sites base s.sp [15, 16] else sites base s.sp [15, 16, 17, 18]) s after ∧ after.mem = s.mem ∧
      after.status = .Running ∧ after.readReg64 .x1 = s.readReg64 .x1 ∧
      after.readReg64 .x2 = s.readReg64 .x2 ∧ after.readReg64 .x3 = s.readReg64 .x3 ∧
      after.readReg64 .x4 = s.readReg64 .x4 ∧ after.readReg64 .x6 = s.readReg64 .x6 ∧
      after.sp = s.sp ∧ after.readReg64 .lr = s.readReg64 .lr ∧
      (if (s.readReg64 .x7).toNat < 128 then
        after.pc = base + 76#64 ∧ after.readReg64 .x5 = s.readReg64 .x5
       else
        after.pc = base + 16#64 ∧ after.readReg64 .x5 = s.readReg64 .x5 + 7#64) := by
  let compared := (s.setPState (evalAddSub .W64 .SUBS (s.readReg64 .x7) 128#64
    none).2.get!).advancePC
  have cmp : Retirement base (observedSite base 15 s) s compared :=
    stepAt (index := ⟨15, by decide⟩) (inst := cmpImm .x7 128) loaded running pc (by decide +kernel)
  have comparedPC : compared.pc = base + 64#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have flag : compared.pstate.c = decide (128 ≤ (s.readReg64 .x7).toNat) := compare_carry _ _
  have branch := stepAt (s := compared) (index := ⟨16, by decide⟩)
    (inst := .bCond .CC 12) loaded running comparedPC (by decide +kernel)
  change Retirement base (observedSite base 16 compared) compared
    (if !compared.pstate.c then compared.setPC (compared.pc + 12#64) else compared.advancePC) at branch
  by_cases last : (s.readReg64 .x7).toNat < 128
  · have carryClear : compared.pstate.c = false := by rw [flag, decide_eq_false (by omega)]
    rw [carryClear] at branch
    let after := compared.setPC (base + 76#64)
    have b : Retirement base (observedSite base 16 compared) compared after := by
      change Retirement base (observedSite base 16 compared) compared (compared.setPC (compared.pc + 12#64)) at branch
      rw [comparedPC, BitVec.add_assoc] at branch
      exact branch
    exact ⟨after, by rw [ite_eq_left last]; exact .step cmp (.step b (.refl _)), rfl, running, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, by simp only [ite_eq_left last]; exact ⟨rfl, rfl⟩⟩
  · have carrySet : compared.pstate.c = true := by rw [flag, decide_eq_true (by omega)]
    rw [carrySet] at branch
    let next := compared.advancePC
    have b : Retirement base (observedSite base 16 compared) compared next := branch
    have nextPC : next.pc = base + 68#64 := by
      change compared.pc + 4#64 = _
      rw [comparedPC, BitVec.add_assoc]
      rfl
    let bumped := advanceRegister next .x5 (s.readReg64 .x5 + 7#64)
    have bump : Retirement base (observedSite base 17 next) next bumped := by
      have step := stepAt (s := next) (index := ⟨17, by decide⟩)
        (inst := .addSubImm .W64 .ADD .x5 .x5 7 false) loaded running nextPC (by decide +kernel)
      rw [eval_add_imm] at step
      exact step
    have bumpedPC : bumped.pc = base + 72#64 := by
      change next.pc + 4#64 = _
      rw [nextPC, BitVec.add_assoc]
      rfl
    let after := bumped.setPC (base + 16#64)
    have back : Retirement base (observedSite base 18 bumped) bumped after := by
      have step := stepAt (s := bumped) (index := ⟨18, by decide⟩)
        (inst := .b (-56)) loaded running bumpedPC (by decide +kernel)
      change Retirement base (observedSite base 18 bumped) bumped (bumped.setPC (bumped.pc + (-56#64))) at step
      rw [bumpedPC, BitVec.add_assoc] at step
      exact step
    exact ⟨after, by rw [ite_eq_right last]; exact .step cmp (.step b (.step bump (.step back (.refl _)))), rfl, running,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [ite_eq_right last]; exact ⟨rfl, rfl⟩⟩

def preserveLoopFrame (s t : State) : Prop :=
  t.mem = s.mem ∧ t.status = .Running ∧
  t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
  t.readReg64 .x3 = s.readReg64 .x3 ∧ t.sp = s.sp ∧ t.readReg64 .lr = s.readReg64 .lr

/-- The state at the end of one ARM64 header group, before any store or return. -/
def groupResult (base : Addr) (s t : State) : Prop :=
  let count := s.readReg64 .x6
  let shift := s.readReg64 .x5
  let byte := (s.mem.read8 (byteAddress s)).zeroExtend 64
  let value := s.readReg64 .x4 ||| ((byte &&& 0x7f#64) <<< shift.toNat)
  if count.toNat < (s.readReg64 .x3).toNat then
    t.readReg64 .x6 = count + 1#64 ∧
    if shift = 28#64 ∧ 16 ≤ byte.toNat then t.pc = base + 88#64
    else t.readReg64 .x4 = value ∧
      if byte.toNat < 128 then t.pc = base + 76#64
      else t.pc = base + 16#64 ∧ t.readReg64 .x5 = shift + 7#64
  else t.pc = base + 88#64

/-- One complete group, including the bounds branch before the only data
load. The memory permission is used only when offset is inside the span. -/
theorem group_steps {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 16#64)
    (shift : (s.readReg64 .x5).toNat < 64)
    (readable : (s.readReg64 .x6).toNat < (s.readReg64 .x3).toNat →
      s.mem.canRead (byteAddress s) 1 = true) :
    ∃ after, Path base (groupSchedule base s.sp (s.readReg64 .x2)
      (s.readReg64 .x6).toNat (s.readReg64 .x5).toNat
      (if (s.readReg64 .x6).toNat < (s.readReg64 .x3).toNat
       then some (UInt8.ofBitVec (s.mem.read8 (byteAddress s))) else none)) s after ∧
      preserveLoopFrame s after ∧
      groupResult base s after := by
  obtain ⟨guarded, guardSteps, guardMem, guardStatus, guardRegs, guardPC⟩ :=
    span_guard_frame_steps loaded running pc
  have guardSP : guarded.sp = s.sp := guardRegs .sp
  by_cases span : (s.readReg64 .x6).toNat < (s.readReg64 .x3).toNat
  · rw [ite_eq_left span] at guardPC
    have address : byteAddress guarded = byteAddress s := by simp only [byteAddress, guardRegs]
    let read := readByte guarded
    have access : Retirement base (observedSite base 6 guarded) guarded read :=
      read_byte_step (guardMem ▸ loaded) guardStatus guardPC
        (by rw [address, guardMem]; exact readable span)
    have readPC : read.pc = base + 28#64 := by
      change guarded.pc + 4#64 = _
      rw [guardPC, BitVec.add_assoc]
      rfl
    have readByteValue :
        read.readReg64 .x7 = (s.mem.read8 (byteAddress s)).zeroExtend 64 := by
      change (((guarded.mem.read8 (byteAddress guarded)).zeroExtend 64).truncate 32).zeroExtend 64 = _
      rw [guardMem, address]
      simp
    have r1 : read.readReg64 .x1 = s.readReg64 .x1 := guardRegs .x1
    have r2 : read.readReg64 .x2 = s.readReg64 .x2 := guardRegs .x2
    have r3 : read.readReg64 .x3 = s.readReg64 .x3 := guardRegs .x3
    have r4 : read.readReg64 .x4 = s.readReg64 .x4 := guardRegs .x4
    have r5 : read.readReg64 .x5 = s.readReg64 .x5 := guardRegs .x5
    have r6 : read.readReg64 .x6 = s.readReg64 .x6 := guardRegs .x6
    have rsp : read.sp = s.sp := guardSP
    have rlr : read.readReg64 .lr = s.readReg64 .lr := guardRegs .lr
    have rmem : read.mem = s.mem := guardMem
    obtain ⟨fifth, fifthSteps, fifthMem, fifthStatus, f1, f2, f3, f4, f5, f6, f7, fsp, flr, fifthPC⟩ :=
      fifth_guard_steps (s := read) (rmem ▸ loaded) guardStatus readPC
    have accessEvent : observedSite base 6 guarded = site base 6 s.sp [⟨byteAddress s, 1⟩] := by
      change site base 6 guarded.sp [⟨byteAddress guarded, 1⟩] = _
      rw [guardSP, address]
    have head := appendPath guardSteps (.step access fifthSteps)
    rw [accessEvent, rsp, r5] at head
    rw [r5, readByteValue] at fifthPC
    have shiftWidth : ((s.readReg64 .x5).toNat = 28) ↔ (s.readReg64 .x5 = 28#64) := by
      rw [BitVec.toNat_eq]
      rfl
    have byteNat : ((UInt8.ofBitVec (s.mem.read8 (byteAddress s))).toNat) =
        ((s.mem.read8 (byteAddress s)).zeroExtend 64).toNat :=
      (BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)).symm
    have addressNat : s.readReg64 .x2 + BitVec.ofNat 64 (s.readReg64 .x6).toNat =
        byteAddress s := by
      simp only [byteAddress, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    by_cases overflow : s.readReg64 .x5 = 28#64 ∧
        16 ≤ ((s.mem.read8 (byteAddress s)).zeroExtend 64).toNat
    · rw [ite_eq_left overflow] at fifthPC
      refine ⟨fifth, ?_, ⟨fifthMem.trans rmem, fifthStatus, f1.trans r1, f2.trans r2,
        f3.trans r3, fsp.trans rsp, flr.trans rlr⟩, ?_⟩
      · simp only [ite_eq_left span, groupSchedule, shiftWidth, byteNat, addressNat,
          ite_eq_left overflow, List.append_nil]
        exact head
      simp only [groupResult, ite_eq_left span, ite_eq_left overflow]
      exact ⟨by rw [f6, r6], fifthPC⟩
    · rw [ite_eq_right overflow] at fifthPC
      obtain ⟨sum, sumSteps, sumMem, sumStatus, a1, a2, a3, a5, a6, a7, asp, alr, sumPC, a4⟩ :=
        accumulate_steps ((fifthMem.trans rmem) ▸ loaded) fifthStatus fifthPC
          (by rw [f5, r5]; exact shift)
      obtain ⟨after, tailSteps, afterMem, afterStatus, t1, t2, t3, t4, t6, tsp, tlr, result⟩ :=
        continuation_steps ((sumMem.trans (fifthMem.trans rmem)) ▸ loaded) sumStatus sumPC
      rw [a7, f7, readByteValue, a5, f5, r5] at result
      have tail := appendPath sumSteps tailSteps
      rw [asp, fsp, rsp, a7, f7, readByteValue] at tail
      refine ⟨after, ?_,
        ⟨afterMem.trans (sumMem.trans (fifthMem.trans rmem)), afterStatus,
          t1.trans (a1.trans (f1.trans r1)), t2.trans (a2.trans (f2.trans r2)),
          t3.trans (a3.trans (f3.trans r3)), tsp.trans (asp.trans (fsp.trans rsp)),
          tlr.trans (alr.trans (flr.trans rlr))⟩, ?_⟩
      · have combined := appendPath head tail
        simp only [ite_eq_left span, groupSchedule, shiftWidth, byteNat, addressNat,
          ite_eq_right overflow]
        by_cases last : ((s.mem.read8 (byteAddress s)).zeroExtend 64).toNat < 128
        · simp only [ite_eq_left last] at combined ⊢
          by_cases fifthShift : s.readReg64 .x5 = 28#64 <;>
            simpa only [fifthShift, ite_true, ite_false, sites, List.map_cons, List.map_nil,
              List.cons_append, List.nil_append] using combined
        · simp only [ite_eq_right last] at combined ⊢
          by_cases fifthShift : s.readReg64 .x5 = 28#64 <;>
            simpa only [fifthShift, ite_true, ite_false, sites, List.map_cons, List.map_nil,
              List.cons_append, List.nil_append] using combined
      simp only [groupResult, ite_eq_left span, ite_eq_right overflow]
      refine ⟨by rw [t6, a6, f6, r6], by rw [t4, a4, f4, r4, f7, readByteValue, f5, r5], ?_⟩
      by_cases stop : ((s.mem.read8 (byteAddress s)).zeroExtend 64).toNat < 128
      · simp only [ite_eq_left stop] at result ⊢
        exact result.1
      · simp only [ite_eq_right stop] at result ⊢
        exact result
  · rw [ite_eq_right span] at guardPC
    refine ⟨guarded, ?_, ⟨guardMem, guardStatus, guardRegs .x1, guardRegs .x2,
      guardRegs .x3, guardSP, guardRegs .lr⟩, ?_⟩
    · simpa only [ite_eq_right span, groupSchedule, List.append_nil] using guardSteps
    simp only [groupResult, ite_eq_right span]
    exact guardPC

/-- The caller supplies the byte extent independently of the descriptor
count. The offset locates the suffix already reached by the instructions. -/
def loopInput (s : State) (offset : Nat) (remaining : List UInt8) : Prop :=
  (s.readReg64 .x6).toNat = offset ∧
  (s.readReg64 .x3).toNat = offset + remaining.length ∧
  ∀ j b, remaining[j]? = some b →
    let a := s.readReg64 .x2 + BitVec.ofNat 64 (offset + j)
    s.mem.canRead a 1 = true ∧ s.mem.read8 a = b.toBitVec

/-- At the exit of the loop the registers hold the reference result, or the
PC selects the refusal path. Up to this point the routine has done no writes. -/
theorem loop_steps {base : Addr} (fuel : Nat) (s : State) (offset : Nat)
    (remaining : List UInt8) (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 16#64)
    (positive : 0 < fuel) (budget : offset + fuel = 5)
    (input : loopInput s offset remaining)
    (shift : (s.readReg64 .x5).toNat = 7 * offset)
    (limit : (s.readReg64 .x4).toNat < 2 ^ (7 * offset)) :
    ∃ after, Path base (loopSchedule base s.sp (s.readReg64 .x2) fuel offset remaining) s after ∧
      preserveLoopFrame s after ∧
      match Snappy.ReadLength.scan fuel (s.readReg64 .x4).toNat remaining with
      | none => after.pc = base + 88#64
      | some (n, rest) => after.pc = base + 76#64 ∧
        (after.readReg64 .x4).toNat = n ∧
        (after.readReg64 .x6).toNat = offset + (remaining.length - rest.length) := by
  induction fuel generalizing s offset remaining with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨cursor, size, bytes⟩ := input
    have offsetSmall : offset ≤ 4 := by omega
    have byteReg : s.readReg64 .x6 = BitVec.ofNat 64 offset :=
      (BitVec.eq_of_toNat_eq (by rw [cursor, BitVec.toNat_ofNat]; omega))
    have canRead : (s.readReg64 .x6).toNat < (s.readReg64 .x3).toNat →
        s.mem.canRead (byteAddress s) 1 = true := by
      intro fit
      cases remaining with
      | nil => simp at size; omega
      | cons head rest =>
        have allowed := (bytes 0 head rfl).1
        simpa only [byteAddress, byteReg, Nat.add_zero] using allowed
    obtain ⟨next, group, frame, result⟩ :=
      group_steps loaded running pc (by omega) canRead
    obtain ⟨mem, running', out, data, total, stack, link⟩ := frame
    cases remaining with
    | nil =>
      have endSpan : ¬ (s.readReg64 .x6).toNat < (s.readReg64 .x3).toNat := by simp [cursor, size]
      simp only [groupResult, ite_eq_right endSpan] at result
      refine ⟨next, ?_, ⟨mem, running', out, data, total, stack, link⟩, result⟩
      rw [ite_eq_right endSpan] at group
      simpa only [cursor, shift, loopSchedule] using group
    | cons b rest =>
      have inSpan : (s.readReg64 .x6).toNat < (s.readReg64 .x3).toNat := by simp [cursor, size]
      have headRead :
          s.mem.read8 (byteAddress s) = b.toBitVec := by
        simpa only [byteAddress, byteReg, Nat.add_zero] using (bytes 0 b rfl).2
      have groupTrace : Path base
          (groupSchedule base s.sp (s.readReg64 .x2) offset (7 * offset) (some b)) s next := by
        rw [ite_eq_left inSpan] at group
        simpa only [cursor, shift, headRead, UInt8.ofBitVec_toBitVec] using group
      have natByte : (b.toBitVec.zeroExtend 64).toNat = b.toNat := by simp
      have width : s.readReg64 .x5 = 28#64 ↔ fuel = 0 := by
        constructor
        · intro h
          rw [h] at shift
          change 28 = 7 * offset at shift
          omega
        · intro zero
          apply BitVec.eq_of_toNat_eq
          change (s.readReg64 .x5).toNat = 28
          omega
      have groupIndex : 4 - fuel = offset := by omega
      simp only [groupResult, ite_eq_left inSpan, headRead, natByte, width, shift] at result
      obtain ⟨advanced, result⟩ := result
      have nextOffset : (next.readReg64 .x6).toNat = offset + 1 := by
        rw [advanced, BitVec.toNat_add, cursor]
        change (offset + 1) % 2 ^ 64 = offset + 1
        omega
      by_cases overflow : fuel = 0 ∧ 16 ≤ b.toNat
      · simp only [ite_eq_left overflow] at result
        simp only [Snappy.ReadLength.scan, ite_eq_left overflow]
        refine ⟨next, ?_, ⟨mem, running', out, data, total, stack, link⟩, result⟩
        have stop : offset = 4 ∧ 16 ≤ b.toNat := ⟨by omega, overflow.2⟩
        simpa only [loopSchedule, ite_eq_left (Or.inl stop), List.append_nil] using groupTrace
      · simp only [ite_eq_right overflow] at result
        obtain ⟨accumulated, result⟩ := result
        have digitBound : b.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
        have accumulate : (next.readReg64 .x4).toNat =
            (s.readReg64 .x4).toNat + (b.toNat % 128) * 2 ^ (7 * offset) := by
          rw [accumulated]
          exact (Snappy.ReadLength.combine_value _ _ offset offsetSmall limit).trans
            (by rw [natByte])
        by_cases last : b.toNat < 128
        · simp only [ite_eq_left last] at result
          simp only [Snappy.ReadLength.scan, ite_eq_right overflow, ite_eq_left last, groupIndex]
          refine ⟨next, ?_, ⟨mem, running', out, data, total, stack, link⟩,
            result, accumulate, ?_⟩
          · simpa only [loopSchedule, ite_eq_left (Or.inr last), List.append_nil] using groupTrace
          · simp [nextOffset]
        · have remain : 0 < fuel := by omega
          simp only [ite_eq_right last] at result
          obtain ⟨back, shifted⟩ := result
          have nextShift : (next.readReg64 .x5).toNat = 7 * (offset + 1) := by
            rw [shifted, BitVec.toNat_add, shift]
            change (7 * offset + 7) % 2 ^ 64 = _
            omega
          have nextBound : (next.readReg64 .x4).toNat < 2 ^ (7 * (offset + 1)) := by
            rw [accumulate]
            rcases (show offset = 0 ∨ offset = 1 ∨ offset = 2 ∨ offset = 3 ∨ offset = 4 by omega)
              with rfl | rfl | rfl | rfl | rfl <;> simp at limit ⊢ <;> omega
          have nextInput : loopInput next (offset + 1) rest := by
            refine ⟨nextOffset, by rw [total, size]; simp; omega, ?_⟩
            intro j b h
            have sourceByte := bytes (j + 1) b h
            rw [data, mem]
            simpa only [Nat.add_assoc, Nat.add_comm 1 j] using sourceByte
          obtain ⟨after, suffixSteps, suffixFrame, suffixResult⟩ :=
            ih next (offset + 1) rest (mem ▸ loaded) running' back remain
              (by omega) nextInput nextShift nextBound
          obtain ⟨m, st, o, a, n, sp, lr⟩ := suffixFrame
          refine ⟨after, ?_, ⟨m.trans mem, st, o.trans out, a.trans data,
            n.trans total, sp.trans stack, lr.trans link⟩, ?_⟩
          · have go : ¬((offset = 4 ∧ 16 ≤ b.toNat) ∨ b.toNat < 128) := by omega
            rw [stack, data] at suffixSteps
            simpa only [loopSchedule, ite_eq_right go] using appendPath groupTrace suffixSteps
          simp only [Snappy.ReadLength.scan, ite_eq_right overflow, ite_eq_right last, groupIndex]
          rw [accumulate] at suffixResult
          cases scan : Snappy.ReadLength.scan fuel
              ((s.readReg64 .x4).toNat + b.toNat % 128 * 2 ^ (7 * offset)) rest with
          | none => simpa only [scan] using suffixResult
          | some pair =>
            obtain ⟨length, suffix⟩ := pair
            simp only [scan] at suffixResult
            obtain ⟨done, value, used⟩ := suffixResult
            have ⟨same, _⟩ := Snappy.ReadLength.scan_some_suffix scan
            have len : suffix.length ≤ rest.length := by simp [same]
            refine ⟨done, value, ?_⟩
            simp only [List.length_cons]
            omega

end Snappy.ReadLength.ARM64
