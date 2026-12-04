import SnappyProofs.FrameUncompress.ARM64LoopEntry
import SnappyProofs.FrameUncompress.ARM64Header
import SnappyProofs.UncompressBlock.ARM64Arithmetic

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (subtract_word32 subtract_carry32 subtract_zero32)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def compareWord (s : State) (src : Reg) (value : BitVec 32) : State :=
  let (_, condition) := AddWithCarry32 (s.readReg32 src) (~~~value) true
  (s.setPState condition).advancePC

theorem compareWordImmediate (base : Addr) (s : State) (src : Reg) (immediate : BitVec 12) :
    (program base).evalInst (.addSubImm .W32 .SUBS .xzr src immediate false) s =
      compareWord s src (immediate.zeroExtend 32) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, compareWord,
    State.readReg, State.writeReg, State.writeReg64]

theorem branchWordDifferent (base : Addr) (s : State) (src : Reg) (value : BitVec 32) (delta : Addr) :
    let compared := compareWord s src value
    (program base).evalInst (.bCond .NE delta) compared =
      compared.setPC (compared.pc + if s.readReg32 src = value then 4#64 else delta) := by
  dsimp only
  have zero : (compareWord s src value).pstate.z = (s.readReg32 src == value) :=
    subtract_zero32 _ _
  by_cases same : s.readReg32 src = value <;>
    simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.advancePC, State.setPC, zero, same]

theorem branchWordAtMost (base : Addr) (s : State) (src : Reg) (value : BitVec 32) (delta : Addr) :
    let compared := compareWord s src value
    (program base).evalInst (.bCond .LS delta) compared =
      compared.setPC (compared.pc + if (s.readReg32 src).toNat ≤ value.toNat then delta else 4#64) := by
  dsimp only
  have carry : (compareWord s src value).pstate.c = decide (value.toNat ≤ (s.readReg32 src).toNat) :=
    subtract_carry32 _ _
  have zero : (compareWord s src value).pstate.z = (s.readReg32 src == value) :=
    subtract_zero32 _ _
  by_cases same : s.readReg32 src = value
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, carry, zero, same]
  · have distinct : (s.readReg32 src).toNat ≠ value.toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
    by_cases below : (s.readReg32 src).toNat ≤ value.toNat
    · have opposite : ¬value.toNat ≤ (s.readReg32 src).toNat := by omega
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, carry, zero, opposite, below]
    · have opposite : value.toNat ≤ (s.readReg32 src).toNat := by omega
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.advancePC, State.setPC, carry, zero, same, opposite, below]

def initialType (base : Addr) (s : State) : State :=
  if s.readReg64 .x26 = 0#64 then s.setPC (base + 132#64)
  else (compareWord (s.advancePC) .x10 255#32).setPC
    (base + if s.readReg32 .x10 = 255#32 then 132#64 else 504#64)

theorem checkInitialType {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 120#64) :
    ∃ rows, WrapperSteps base rows s (initialType base s) ∧ rows.length ≤ 3 ∧
      rows.map (fun row => row.1.val) = (if s.readReg64 .x26 = 0#64 then [30] else [30, 31, 32]) := by
  by_cases later : s.readReg64 .x26 = 0#64
  · have effect : (program base).evalInst (.cbz .W64 false .x26 12) s = initialType base s := by
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.setPC, pc, initialType, later, BitVec.add_assoc]
    exact ⟨_, WrapperSteps.one (s := s) ⟨30, by decide⟩ pc (by decide +kernel) image running effect,
      by change 1 ≤ 3; decide, by rw [ite_eq_left later] <;> rfl⟩
  · have step : (program base).evalInst (.cbz .W64 false .x26 12) s = s.advancePC := by
      simp [Program.evalInst, execInstWithSvc, State.readReg, later]
    have first := WrapperSteps.one (s := s) ⟨30, by decide⟩ pc (by decide +kernel) image running step
    let next := s.advancePC
    let compared := compareWord next .x10 255#32
    have pcA : next.pc = base + 124#64 := by simp [next, State.advancePC, pc, BitVec.add_assoc]
    have pcB : compared.pc = base + 128#64 := by simp [compared, compareWord, State.advancePC, State.setPState, pcA, BitVec.add_assoc]
    have cmp := WrapperSteps.one (s := next) ⟨31, by decide⟩ pcA (by decide +kernel) image running
      (compareWordImmediate base next .x10 255)
    have route : (program base).evalInst (.bCond .NE 376) compared = initialType base s := by
      have branch := branchWordDifferent base next .x10 255#32 376
      change (program base).evalInst (.bCond .NE 376) compared =
        compared.setPC (compared.pc + if s.readReg32 .x10 = 255#32 then 4#64 else 376#64) at branch
      rw [branch, pcB]
      by_cases id : s.readReg32 .x10 = 255#32 <;>
        simp [initialType, compared, next, later, id, BitVec.add_assoc]
    have last := WrapperSteps.one (s := compared) ⟨32, by decide⟩ pcB (by decide +kernel) image running route
    exact ⟨_, first.append (cmp.append last), by change 3 ≤ 3; decide, by rw [ite_eq_right later] <;> rfl⟩

theorem subtractWordImmediate (base : Addr) (s : State) (dst src : Reg) (immediate : BitVec 12) :
    (program base).evalInst (.addSubImm .W32 .SUB dst src immediate false) s =
      (s.writeReg .W32 dst ((s.readReg32 src - immediate.zeroExtend 32).zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    subtract_word32]

def reservedType (base : Addr) (s : State) : State :=
  let indexed := (s.writeReg .W32 .x11 ((s.readReg32 .x10 - 2#32).zeroExtend 64)).advancePC
  (compareWord indexed .x11 125#32).setPC
    (base + if 2 ≤ (s.readReg32 .x10).toNat ∧ (s.readReg32 .x10).toNat < 128 then 512#64 else 144#64)

theorem checkReservedType {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 132#64) :
    ∃ rows, WrapperSteps base rows s (reservedType base s) ∧ rows.length = 3 ∧
      rows.map (fun row => row.1.val) = [33, 34, 35] := by
  let indexed := (s.writeReg .W32 .x11 ((s.readReg32 .x10 - 2#32).zeroExtend 64)).advancePC
  let compared := compareWord indexed .x11 125#32
  have pcA : indexed.pc = base + 136#64 := by simp [indexed, State.advancePC, State.writeReg, State.writeReg64, pc, BitVec.add_assoc]
  have pcB : compared.pc = base + 140#64 := by simp [compared, compareWord, State.advancePC, State.setPState, pcA, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨33, by decide⟩ pc (by decide +kernel) image running
    (subtractWordImmediate base s .x11 .x10 2)
  have second := WrapperSteps.one (s := indexed) ⟨34, by decide⟩ pcA (by decide +kernel) image running
    (compareWordImmediate base indexed .x11 125)
  have projected : indexed.readReg32 .x11 = s.readReg32 .x10 - 2#32 := by
    simp [indexed, State.readReg32, State.writeReg, State.readReg64, State.writeReg64, State.advancePC,
      RegFile.read, RegFile.write]
  have route : (program base).evalInst (.bCond .LS 372) compared = reservedType base s := by
    have branch := branchWordAtMost base indexed .x11 125#32 372
    change (program base).evalInst (.bCond .LS 372) compared =
      compared.setPC (compared.pc + if (indexed.readReg32 .x11).toNat ≤ 125 then 372#64 else 4#64) at branch
    rw [branch, pcB, projected]
    simp only [unskippableGuard]
    by_cases restricted : 2 ≤ (s.readReg32 .x10).toNat ∧ (s.readReg32 .x10).toNat < 128 <;>
      simp [reservedType, compared, indexed, restricted, BitVec.add_assoc]
  have third := WrapperSteps.one (s := compared) ⟨35, by decide⟩ pcB (by decide +kernel) image running route
  exact ⟨_, first.append (second.append third), rfl, rfl⟩

end Snappy.FrameUncompress.ARM64
