import SnappyProofs.Compress.ARM64Gate

namespace Snappy.Compress.ARM64

open Arm64
open Snappy.CompressSize (divSixShiftAdd)

def capacityStep (s : State) (left right : Reg) (shift : ShiftType) (amount : Nat) : State :=
  assign s .x9 (s.readReg64 left + shift64 (s.readReg64 right) shift amount)

@[simp] theorem capacityStep_result (s : State) (left right : Reg) (shift : ShiftType) (amount : Nat) :
    (capacityStep s left right shift amount).readReg64 .x9 =
      s.readReg64 left + shift64 (s.readReg64 right) shift amount := by
  simp [capacityStep, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]

@[simp] theorem capacityStep_count (s : State) (left right : Reg) (shift : ShiftType) (amount : Nat) :
    (capacityStep s left right shift amount).readReg64 .x20 = s.readReg64 .x20 := by
  exact assignOther s _ (by decide)

@[simp] theorem capacityStep_pc (s : State) (left right : Reg) (shift : ShiftType) (amount : Nat) :
    (capacityStep s left right shift amount).pc = s.pc + 4#64 := rfl

theorem replay_capacity_value {base : Addr} {s : State} (loaded : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 72#64) :
    ∃ after trace, WrapperSteps base 7 trace s after ∧
      after.pc = base + 100#64 ∧ after.readReg64 .x9 = MaxBytes (s.readReg64 .x20) ∧
      after.mem = s.mem ∧ after.sp = s.sp ∧ after.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 9#5 → after.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
      trace = fetches base [72, 76, 80, 84, 88, 92, 96] := by
  let a := capacityStep s .x20 .x20 .LSL 2
  let b := capacityStep a .x9 .x9 .LSL 4
  let c := capacityStep b .x9 .x9 .LSL 8
  let d := capacityStep c .x9 .x9 .LSL 16
  let e := capacityStep d .x20 .x9 .LSL 1
  let f := capacityStep e .x20 .x9 .LSR 34
  let after := assign f .x9 (f.readReg64 .x9 + 56#64)
  have pcA : a.pc = base + 76#64 := by simp [a, pc, BitVec.add_assoc]
  have pcB : b.pc = base + 80#64 := by simp [b, pcA, BitVec.add_assoc]
  have pcC : c.pc = base + 84#64 := by simp [c, pcB, BitVec.add_assoc]
  have pcD : d.pc = base + 88#64 := by simp [d, pcC, BitVec.add_assoc]
  have pcE : e.pc = base + 92#64 := by simp [e, pcD, BitVec.add_assoc]
  have pcF : f.pc = base + 96#64 := by simp [f, pcE, BitVec.add_assoc]
  have aStep := WrapperSteps.oneAs ⟨18, by decide⟩ pc (by decide +kernel) loaded running
    (eval_add base s .x9 .x20 .x20 .LSL 2)
  have bStep := WrapperSteps.oneAs ⟨19, by decide⟩ pcA (by decide +kernel) loaded running
    (eval_add base a .x9 .x9 .x9 .LSL 4)
  have cStep := WrapperSteps.oneAs ⟨20, by decide⟩ pcB (by decide +kernel) loaded running
    (eval_add base b .x9 .x9 .x9 .LSL 8)
  have dStep := WrapperSteps.oneAs ⟨21, by decide⟩ pcC (by decide +kernel) loaded running
    (eval_add base c .x9 .x9 .x9 .LSL 16)
  have eStep := WrapperSteps.oneAs ⟨22, by decide⟩ pcD (by decide +kernel) loaded running
    (eval_add base d .x9 .x20 .x9 .LSL 1)
  have fStep := WrapperSteps.oneAs ⟨23, by decide⟩ pcE (by decide +kernel) loaded running
    (eval_add base e .x9 .x20 .x9 .LSR 34)
  have last := WrapperSteps.oneAs ⟨24, by decide⟩ pcF (by decide +kernel) loaded running
    (eval_add_imm base f .x9 .x9 56)
  refine ⟨after, _, ((((((aStep.append bStep).append cStep).append dStep).append eStep).append fStep).append last),
    ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · rw [show after.pc = f.pc + 4#64 from rfl, pcF, BitVec.add_assoc]
    rfl
  · have result : after.readReg64 .x9 = f.readReg64 .x9 + 56#64 := by
      simp [after, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]
    simp only [result, f, e, d, c, b, a, capacityStep_result, capacityStep_count, MaxBytes,
      divSixShiftAdd, shift64]
    rfl
  · intro i other
    exact (assignOther f _ other).trans ((assignOther e _ other).trans
      ((assignOther d _ other).trans ((assignOther c _ other).trans ((assignOther b _ other).trans
        ((assignOther a _ other).trans (assignOther s _ other))))))
  · simp [instructionAccess, fetches, fetchAt, pc, pcA, pcB, pcC, pcD, pcE, pcF]

end Snappy.Compress.ARM64
