import SnappyProofs.FrameCompress.ARM64Input
import SnappyProofs.UncompressBlock.ARM64Arithmetic

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access subtract_carry)

def smallBufferLabel (base : Addr) : Addr := base + 448#64

def compare (s : State) (dst source : Reg) (rhs : Addr) : State :=
  let (result, flags) := AddWithCarry64 (s.readReg64 source) (~~~rhs) true
  ((s.writeReg64 dst result).setPState flags).advancePC

theorem evalCompare (base : Addr) (s : State) (first second : Reg) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr first second .LSL 0) s =
      compare s .xzr first (s.readReg64 second) := by
  simp [Program.evalInst, execInstWithSvc, compare, evalAddSub, shiftVal, shift64, State.readReg, State.writeReg]

theorem branchBelow (base : Addr) (s : State) (source destination : Reg) (rhs pc delta failure success : Addr)
    (atPC : (compare s destination source rhs).pc = base + pc)
    (jump : pc + delta = failure) (next : pc + 4#64 = success) :
    (program base).evalInst (.bCond .CC delta) (compare s destination source rhs) =
      (compare s destination source rhs).setPC
        (if (s.readReg64 source).toNat < rhs.toNat then base + failure else base + success) := by
  let tested := compare s destination source rhs
  have atBranch : tested.pc = base + pc := atPC
  have carry : tested.pstate.c = decide (rhs.toNat ≤ (s.readReg64 source).toNat) := subtract_carry _ _
  change (program base).evalInst (.bCond .CC delta) tested =
    tested.setPC (if (s.readReg64 source).toNat < rhs.toNat then base + failure else base + success)
  by_cases small : (s.readReg64 source).toNat < rhs.toNat
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, atBranch, carry,
      small, Nat.not_le.mpr small, BitVec.add_assoc, jump]
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, State.advancePC,
      atBranch, carry, small, Nat.le_of_not_gt small, BitVec.add_assoc, next]

theorem evalMoveZero (base : Addr) (s : State) (destination : Reg) (value : BitVec 16) (shift : Nat) :
    (program base).evalInst (.moveWide .W64 .MOVZ destination value shift) s =
      assign s destination (value.zeroExtend 64 <<< shift) := by
  simp [Program.evalInst, execInstWithSvc, execMoveWide, assign, State.writeReg]

set_option maxHeartbeats 1500000 in
theorem replay_scratch_gate_observed {base : Addr} {s : State}
    (image : Loaded base s.mem) (running : s.status = .Running) (pc : s.pc = base + 48#64)
    (scratchRead : s.mem.canRead (s.readReg64 .x21) 8 = true) :
    ∃ next trace, LocalPath base 5 trace s next ∧ next.mem = s.mem ∧ next.status = .Running ∧
      next.sp = s.sp ∧
      next.pc = (if (s.mem.read64 (s.readReg64 .x21)).toNat < scratchBytes
        then smallBufferLabel base else base + 68#64) ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → next.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      trace = Schedule.scratch base (s.readReg64 .x21) := by
  let a := assign s .x9 (s.mem.read64 (s.readReg64 .x21))
  let b := assign a .x10 43736
  let c := assign b .x10 109272
  let compared := compare c .xzr .x9 (c.readReg64 .x10)
  let next := compared.setPC (if (c.readReg64 .x9).toNat < (c.readReg64 .x10).toNat
    then base + 448#64 else base + 68#64)
  have pcA : a.pc = base + 52#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have pcB : b.pc = base + 56#64 := by rw [assignPC, pcA, BitVec.add_assoc]; rfl
  have pcC : c.pc = base + 60#64 := by rw [assignPC, pcB, BitVec.add_assoc]; rfl
  have pcCmp : compared.pc = base + 64#64 := by
    simp [compared, compare, State.advancePC, State.setPState, State.writeReg64, pcC, BitVec.add_assoc]
  have read : s.mem.canRead (s.readReg64 (.gpr 21) + 0#64) 8 = true := by simpa using scratchRead
  have effectA : (program base).evalInst (.ldr .W64 .X64 false .x9 (.Offset .x21 0)) s = a := by
    have actual := evalRead64 base s .x9 21 0#64 read
    change (program base).evalInst (.ldr .W64 .X64 false .x9 (.Offset .x21 0#64)) s =
      assign s .x9 (s.mem.read64 (s.readReg64 .x21 + 0#64)) at actual
    rw [BitVec.add_zero] at actual
    exact actual
  have effectB : (program base).evalInst (.moveWide .W64 .MOVZ .x10 43736 0) a = b :=
    evalMoveZero base a .x10 43736 0
  have effectC : (program base).evalInst (.moveWide .W64 .MOVK .x10 1 16) b = c := by
    simp [Program.evalInst, execInstWithSvc, execMoveWide, b, c, assign, State.writeReg, State.writeReg64,
      RegFile.write, State.advancePC]
    funext i
    by_cases equal : i = 10#5
    · simp [equal, State.readReg, State.readReg64, RegFile.read]
    · simp [equal]
  have load := LocalPath.one ⟨12, by decide⟩ pc (by decide +kernel) image running effectA
  have low := LocalPath.one ⟨13, by decide⟩ pcA (by decide +kernel) image running effectB
  have high := LocalPath.one ⟨14, by decide⟩ pcB (by decide +kernel) image running effectC
  have cmp := LocalPath.one ⟨15, by decide⟩ pcC (by decide +kernel) image running (evalCompare base c .x9 .x10)
  have jump := LocalPath.one ⟨16, by decide⟩ pcCmp (by decide +kernel) image running
    (branchBelow base c .x9 .xzr (c.readReg64 .x10) 64 384 448 68 pcCmp (by decide) (by decide))
  refine ⟨next, _, load.append (low.append (high.append (cmp.append jump))), rfl, running, rfl, ?_, ?_, ?_⟩
  · simp [next, c, b, a, assign, State.setPC, State.advancePC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, smallBufferLabel, scratchBytes]
  · intro r notLow notHigh
    change c.readReg64 (.gpr r) = _
    exact (assignOther b _ notHigh).trans ((assignOther a _ notHigh).trans (assignOther s _ notLow))
  · simp [Schedule.scratch, Schedule.fetch, Schedule.read, instructionAccess,
      Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, pc, pcA, pcB, pcC, pcCmp]


theorem replay_scratch_gate {base : Addr} {s : State}
    (image : Loaded base s.mem) (running : s.status = .Running) (pc : s.pc = base + 48#64)
    (scratchRead : s.mem.canRead (s.readReg64 .x21) 8 = true) :
    ∃ next trace, LocalPath base 5 trace s next ∧ next.mem = s.mem ∧ next.status = .Running ∧
      next.sp = s.sp ∧
      next.pc = (if (s.mem.read64 (s.readReg64 .x21)).toNat < scratchBytes
        then smallBufferLabel base else base + 68#64) ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → next.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  obtain ⟨next, trace, path, mem, live, sp, finish, keep, _⟩ :=
    replay_scratch_gate_observed image running pc scratchRead
  exact ⟨next, trace, path, mem, live, sp, finish, keep⟩

end Snappy.FrameCompress.ARM64
