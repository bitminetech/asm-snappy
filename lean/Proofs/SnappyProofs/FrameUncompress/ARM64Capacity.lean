import SnappyProofs.FrameUncompress.ARM64Arguments
import SnappyProofs.UncompressBlock.ARM64TransferGuards

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (subtract_carry subtract_word)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def subtractFlags (s : State) (dst src : Reg) (value : Addr) : State :=
  let (difference, condition) := AddWithCarry64 (s.readReg64 src) (~~~value) true
  ((s.writeReg64 dst difference).setPState condition).advancePC

theorem subtractImmediate (base : Addr) (s : State) (dst src : Reg) (value : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .SUBS dst src value false) s =
      subtractFlags s dst src (value.zeroExtend 64) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, subtractFlags,
    State.readReg, State.writeReg]

theorem subtractRegisters (base : Addr) (s : State) (dst src sub : Reg) :
    (program base).evalInst (.addSubShift .W64 .SUBS dst src sub .LSL 0) s =
      subtractFlags s dst src (s.readReg64 sub) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, subtractFlags,
    State.readReg, State.writeReg, shiftVal, shift64]

theorem branchBelow (base : Addr) (s : State) (dst src : Reg) (value delta : Addr) :
    let compared := subtractFlags s dst src value
    (program base).evalInst (.bCond .CC delta) compared =
      compared.setPC (compared.pc + if (s.readReg64 src).toNat < value.toNat then delta else 4#64) := by
  dsimp only
  have carry : (subtractFlags s dst src value).pstate.c =
      decide (value.toNat ≤ (s.readReg64 src).toNat) :=
    subtract_carry _ _
  by_cases small : (s.readReg64 src).toNat < value.toNat
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, carry,
      small, Nat.not_le.mpr small]
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.advancePC, State.setPC,
      carry, small, Nat.le_of_not_gt small]

def checkHeader (base : Addr) (s : State) : State :=
  let compared := subtractFlags s .x9 .x9 24#64
  compared.setPC (base + if (s.readReg64 .x9).toNat < 24 then 496#64 else 64#64)

def checkLength (base : Addr) (s : State) : State :=
  let compared := subtractFlags s .xzr .x9 (s.readReg64 .x21)
  compared.setPC (base + if (s.readReg64 .x9).toNat < (s.readReg64 .x21).toNat then 496#64 else 72#64)

theorem checkHeaderPath {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 56#64) :
    ∃ rows, WrapperSteps base rows s (checkHeader base s) ∧ rows.length = 2 ∧
      rows.map (fun row => row.1.val) = [14, 15] := by
  let compared := subtractFlags s .x9 .x9 24#64
  have nextPC : compared.pc = base + 60#64 := by
    simp [compared, subtractFlags, State.advancePC, State.writeReg64, State.setPState, pc, BitVec.add_assoc]
  have sub := WrapperSteps.one (s := s) ⟨14, by decide⟩ pc (by decide +kernel) image running
    (subtractImmediate base s .x9 .x9 24)
  have effect : (program base).evalInst (.bCond .CC 436) compared = checkHeader base s := by
    have resolved := branchBelow base s .x9 .x9 24#64 436
    change (program base).evalInst (.bCond .CC 436) compared =
      compared.setPC (compared.pc + if (s.readReg64 .x9).toNat < 24 then 436#64 else 4#64) at resolved
    rw [resolved, nextPC]
    by_cases small : (s.readReg64 .x9).toNat < 24 <;>
      simp [checkHeader, compared, small, BitVec.add_assoc]
  have branch := WrapperSteps.one (s := compared) ⟨15, by decide⟩ nextPC (by decide +kernel) image running effect
  exact ⟨_, sub.append branch, rfl, rfl⟩

theorem checkLengthPath {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 64#64) :
    ∃ rows, WrapperSteps base rows s (checkLength base s) ∧ rows.length = 2 ∧
      rows.map (fun row => row.1.val) = [16, 17] := by
  let compared := subtractFlags s .xzr .x9 (s.readReg64 .x21)
  have nextPC : compared.pc = base + 68#64 := by
    simp [compared, subtractFlags, State.advancePC, State.writeReg64, State.setPState, pc, BitVec.add_assoc]
  have cmp := WrapperSteps.one (s := s) ⟨16, by decide⟩ pc (by decide +kernel) image running
    (subtractRegisters base s .xzr .x9 .x21)
  have effect : (program base).evalInst (.bCond .CC 428) compared = checkLength base s := by
    rw [branchBelow]
    by_cases small : (s.readReg64 .x9).toNat < (s.readReg64 .x21).toNat <;>
      simp [checkLength, compared, nextPC, small, BitVec.add_assoc]
  have branch := WrapperSteps.one (s := compared) ⟨17, by decide⟩ nextPC (by decide +kernel) image running effect
  exact ⟨_, cmp.append branch, rfl, rfl⟩

private theorem available {base : Addr} {s : State} (fits : 24 ≤ (s.readReg64 .x9).toNat) :
    ((checkHeader base s).readReg64 .x9).toNat = (s.readReg64 .x9).toNat - 24 := by
  have value : (checkHeader base s).readReg64 .x9 = s.readReg64 .x9 - 24#64 := by
    change (AddWithCarry64 (s.readReg64 .x9) (~~~24#64) true).1 = _
    exact subtract_word (s.readReg64 .x9) 24#64
  rw [value]
  exact BitVec.toNat_sub_of_le (show (24#64).toNat ≤ (s.readReg64 .x9).toNat from fits)

def capacityResult (base : Addr) (s : State) : State :=
  if (s.readReg64 .x9).toNat < 24 then checkHeader base s else checkLength base (checkHeader base s)

theorem checkCapacity {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 56#64) :
    ∃ rows, WrapperSteps base rows s (capacityResult base s) ∧ rows.length ≤ 4 ∧
      (capacityResult base s).pc =
        base + (if (s.readReg64 .x9).toNat < 24 + (s.readReg64 .x21).toNat then 496#64 else 72#64) ∧
      rows.map (fun row => row.1.val) = if (s.readReg64 .x9).toNat < 24 then [14, 15] else [14, 15, 16, 17] := by
  obtain ⟨rows, first, length, listed⟩ := checkHeaderPath image running pc
  by_cases small : (s.readReg64 .x9).toNat < 24
  · have insufficient : (s.readReg64 .x9).toNat < 24 + (s.readReg64 .x21).toNat := by omega
    refine ⟨rows, ?_, by omega, ?_, ?_⟩
    · simpa only [capacityResult, ite_eq_left small] using first
    · simp [capacityResult, checkHeader, small, insufficient, State.setPC]
    · simpa only [ite_eq_left small] using listed
  · have middle : (checkHeader base s).pc = base + 64#64 := by simp [checkHeader, small, State.setPC]
    obtain ⟨rest, second, size, tailSites⟩ := checkLengthPath (s := checkHeader base s) image running middle
    refine ⟨rows ++ rest, ?_, by simp [length, size], ?_, ?_⟩
    · simpa only [capacityResult, ite_eq_right small] using first.append second
    · have need : (checkHeader base s).readReg64 .x21 = s.readReg64 .x21 := by
        simp [checkHeader, subtractFlags, State.setPC, State.setPState, State.advancePC,
          State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
      have room := available (base := base) (Nat.le_of_not_gt small)
      have equivalent : (s.readReg64 .x9).toNat - 24 < (s.readReg64 .x21).toNat ↔
          (s.readReg64 .x9).toNat < 24 + (s.readReg64 .x21).toNat := by omega
      have target : (checkLength base (checkHeader base s)).pc =
          base + if (s.readReg64 .x9).toNat - 24 < (s.readReg64 .x21).toNat then 496#64 else 72#64 := by
        rw [checkLength, State.setPC, need, room]
      simpa only [capacityResult, ite_eq_right small, equivalent] using target
    · rw [List.map_append, listed, tailSites, ite_eq_right small] <;> rfl

end Snappy.FrameUncompress.ARM64
