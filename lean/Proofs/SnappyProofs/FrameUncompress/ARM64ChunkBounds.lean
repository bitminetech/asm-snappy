import SnappyProofs.FrameUncompress.ARM64LoopEntry

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (subtract_carry subtract_word subtract_zero)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem subtractConstant (base : Addr) (s : State) (dst src : Reg) (immediate : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .SUB dst src immediate false) s =
      (s.writeReg64 dst (s.readReg64 src - immediate.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, State.readReg64, subtract_word]

theorem branchAbove (base : Addr) (s : State) (dst src : Reg) (value delta : Addr) :
    let compared := subtractFlags s dst src value
    (program base).evalInst (.bCond .HI delta) compared =
      compared.setPC (compared.pc + if value.toNat < (s.readReg64 src).toNat then delta else 4#64) := by
  dsimp only
  have carry : (subtractFlags s dst src value).pstate.c =
      decide (value.toNat ≤ (s.readReg64 src).toNat) := subtract_carry _ _
  have zero : (subtractFlags s dst src value).pstate.z = (s.readReg64 src == value) := subtract_zero _ _
  by_cases same : s.readReg64 src = value
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.advancePC, State.setPC, carry, zero, same]
  · have distinct : (s.readReg64 src).toNat ≠ value.toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
    by_cases above : value.toNat < (s.readReg64 src).toNat
    · have enough : value.toNat ≤ (s.readReg64 src).toNat := by omega
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, carry, zero, same, enough, above]
    · have smaller : ¬value.toNat ≤ (s.readReg64 src).toNat := by omega
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.advancePC, State.setPC, carry, smaller, above]

def bodyRemaining (s : State) : State :=
  let remaining := remainingInput s
  (remaining.writeReg64 .x9 (remaining.readReg64 .x9 - 4#64)).advancePC

def bodyRoomTest (base : Addr) (s : State) : State :=
  let remaining := bodyRemaining s
  (subtractFlags remaining .xzr .x28 (remaining.readReg64 .x9)).setPC
    (base + if (s.readReg64 .x20).toNat - (s.readReg64 .x24).toNat - 4 < (s.readReg64 .x28).toNat
      then 536#64 else 160#64)

theorem checkBodyRoom {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 144#64) (headerFits : (s.readReg64 .x24).toNat + 4 ≤ (s.readReg64 .x20).toNat) :
    ∃ rows, WrapperSteps base rows s (bodyRoomTest base s) ∧ rows.length = 4 ∧
      rows.map (fun row => row.1.val) = [36, 37, 38, 39] := by
  let remaining := remainingInput s
  let payload := bodyRemaining s
  let compared := subtractFlags payload .xzr .x28 (payload.readReg64 .x9)
  have pcA : remaining.pc = base + 148#64 := by
    simp [remaining, remainingInput, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have pcB : payload.pc = base + 152#64 := by
    simp [payload, bodyRemaining, remaining, State.advancePC, State.writeReg64, pcA, BitVec.add_assoc]
  have pcC : compared.pc = base + 156#64 := by
    simp [compared, subtractFlags, State.advancePC, State.writeReg64, State.setPState, pcB, BitVec.add_assoc]
  have remainingCount : (remaining.readReg64 .x9).toNat = (s.readReg64 .x20).toNat - (s.readReg64 .x24).toNat := by
    change (s.readReg64 .x20 - s.readReg64 .x24).toNat = _
    have ordered : (s.readReg64 .x24).toNat ≤ (s.readReg64 .x20).toNat := by omega
    exact BitVec.toNat_sub_of_le ordered
  have bodyCount : (payload.readReg64 .x9).toNat = (s.readReg64 .x20).toNat - (s.readReg64 .x24).toNat - 4 := by
    change (remaining.readReg64 .x9 - 4#64).toNat = _
    have enough : (4#64).toNat ≤ (remaining.readReg64 .x9).toNat := by
      change 4 ≤ (remaining.readReg64 .x9).toNat
      rw [remainingCount]
      omega
    exact (BitVec.toNat_sub_of_le enough).trans (congrArg (· - 4) remainingCount)
  have selected : payload.readReg64 .x28 = s.readReg64 .x28 := by
    simp [payload, bodyRemaining, remainingInput, State.advancePC, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write]
  have first := WrapperSteps.one (s := s) ⟨36, by decide⟩ pc (by decide +kernel) image running
    (subtractRegister base s .x9 .x20 .x24)
  have second := WrapperSteps.one (s := remaining) ⟨37, by decide⟩ pcA (by decide +kernel) image running
    (subtractConstant base remaining .x9 .x9 4)
  have third := WrapperSteps.one (s := payload) ⟨38, by decide⟩ pcB (by decide +kernel) image running
    (subtractRegisters base payload .xzr .x28 .x9)
  have action : (program base).evalInst (.bCond .HI 380) compared = bodyRoomTest base s := by
    have resolved := branchAbove base payload .xzr .x28 (payload.readReg64 .x9) 380
    change (program base).evalInst (.bCond .HI 380) compared = compared.setPC
      (compared.pc + if (payload.readReg64 .x9).toNat < (payload.readReg64 .x28).toNat then 380#64 else 4#64) at resolved
    rw [resolved, pcC, bodyCount, selected]
    by_cases long : (s.readReg64 .x20).toNat - (s.readReg64 .x24).toNat - 4 < (s.readReg64 .x28).toNat <;>
      simp [bodyRoomTest, compared, payload, long, BitVec.add_assoc]
  have fourth := WrapperSteps.one (s := compared) ⟨39, by decide⟩ pcC (by decide +kernel) image running action
  exact ⟨_, first.append (second.append (third.append fourth)), rfl, rfl⟩

end Snappy.FrameUncompress.ARM64
