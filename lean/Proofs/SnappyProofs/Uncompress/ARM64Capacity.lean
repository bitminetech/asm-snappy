import SnappyProofs.Uncompress.ARM64Machine
import SnappyProofs.Uncompress.ARM64Shape
import SnappyProofs.Uncompress.ARM64Reference
import SnappyProofs.UncompressBlock.ARM64TransferGuards

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (subtract_carry subtract_word)
open Snappy.GetUncompressedLength.ARM64 (restore_pair pullPair)

def sizeRefusal (base : Addr) : Addr := base + 148

def restoreEntry (base : Addr) : Addr := base + 152

private theorem branch_status_effect (base : Addr) (s : State) (pc delta success : Addr)
    (wherePC : s.pc = base + pc) (next : pc + 4#64 = success)
    (failure : pc + delta = 152) :
    (program base).evalInst (.cbz .W64 true .x0 delta) s =
      s.setPC (if s.readReg64 .x0 = 0#64 then base + success else restoreEntry base) := by
  have condition : s.readReg .W64 .x0 = s.readReg64 .x0 := rfl
  by_cases ok : s.readReg64 .x0 = 0#64
  · simp [Program.evalInst, execInstWithSvc, wherePC, condition, ok, next,
      State.advancePC, State.setPC, BitVec.add_assoc]
  · simp [Program.evalInst, execInstWithSvc, wherePC, condition, ok, failure, restoreEntry,
      State.setPC, BitVec.add_assoc]

theorem reader_dispatch {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 60#64) :
    WrapperSteps base 1 (instructionAccess s (.cbz .W64 true .x0 92)) s
      (s.setPC (if s.readReg64 .x0 = 0#64 then base + 64 else restoreEntry base)) :=
  WrapperSteps.oneAs ⟨15, by decide⟩ pc (by decide +kernel) image running
    (branch_status_effect base s 60 92 64 pc (by decide +kernel) (by decide +kernel))

theorem reader_dispatch_shape {base : Addr} {view : WrapperAddresses} {s : State}
    (image : Loaded base s.mem) (running : s.status = .Running) (pc : s.pc = base + 60#64) :
    Shaped base view [15] s
      (s.setPC (if s.readReg64 .x0 = 0#64 then base + 64 else restoreEntry base)) :=
  Shaped.one ⟨15, by decide⟩ pc (by decide +kernel) image running
    (branch_status_effect base s 60 92 64 pc (by decide +kernel) (by decide +kernel))
    (by simp [memoryOperands])

theorem decoder_dispatch {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 124#64) :
    WrapperSteps base 1 (instructionAccess s (.cbz .W64 true .x0 28)) s
      (s.setPC (if s.readReg64 .x0 = 0#64 then base + 128 else restoreEntry base)) :=
  WrapperSteps.oneAs ⟨31, by decide⟩ pc (by decide +kernel) image running
    (branch_status_effect base s 124 28 128 pc (by decide +kernel) (by decide +kernel))

theorem decoder_dispatch_shape {base : Addr} {view : WrapperAddresses} {s : State}
    (image : Loaded base s.mem) (running : s.status = .Running) (pc : s.pc = base + 124#64) :
    Shaped base view [31] s
      (s.setPC (if s.readReg64 .x0 = 0#64 then base + 128 else restoreEntry base)) :=
  Shaped.one ⟨31, by decide⟩ pc (by decide +kernel) image running
    (branch_status_effect base s 124 28 128 pc (by decide +kernel) (by decide +kernel))
    (by simp [memoryOperands])

def readLocalLength (s : State) : State := pullPair (.gpr 4) (.gpr 5) 112 s

def readCapacity (s : State) : State :=
  (s.writeReg64 (.gpr 6) (s.mem.read64 (s.readReg64 .x19))).advancePC

private theorem read_capacity_effect (base : Addr) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x19) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr 6) (.Offset .x19 0)) s = readCapacity s := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg, Memory.readSized, MemWidth.bytes, readCapacity,
    show s.mem.canRead (s.regs.read 19#5) 8 = true from readable]

theorem read_capacity_shape {base : Addr} {view : WrapperAddresses} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 64#64)
    (aligned : s.spAligned = true) (low : s.mem.canRead (s.sp + 112#64) 8 = true)
    (high : s.mem.canRead (s.sp + 112#64 + 8#64) 8 = true)
    (capacity : s.mem.canRead (s.readReg64 .x19) 8 = true)
    (frame : s.sp = view.frame) (output : s.readReg64 .x19 = view.output) :
    Shaped base view [16, 17] s (readCapacity (readLocalLength s)) := by
  have localPair := Shaped.one (view := view) ⟨16, by decide⟩ pc (by decide +kernel) image running
    (restore_pair (program base) s (.gpr 4) (.gpr 5) 112 aligned low high)
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;> exact frame)
  have next : (readLocalLength s).pc = base + 68#64 := by
    simp [readLocalLength, pullPair, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have readerCap : (readLocalLength s).mem.canRead ((readLocalLength s).readReg64 .x19) 8 = true := by
    simpa [readLocalLength, pullPair, State.advancePC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write] using capacity
  have itsCapacity := Shaped.one (view := view) ⟨17, by decide⟩ next (by decide +kernel) image running
    (read_capacity_effect base (readLocalLength s) readerCap)
    (by
      intro op member
      simp [memoryOperands] at member
      subst op
      have still : (readLocalLength s).readReg64 .x19 = s.readReg64 .x19 := by
        simp [readLocalLength, pullPair, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
      exact still.trans output)
  exact localPair.append itsCapacity

theorem read_capacity {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 64#64)
    (aligned : s.spAligned = true) (low : s.mem.canRead (s.sp + 112#64) 8 = true)
    (high : s.mem.canRead (s.sp + 112#64 + 8#64) 8 = true)
    (capacity : s.mem.canRead (s.readReg64 .x19) 8 = true) :
    ∃ trace, WrapperSteps base 2 trace s (readCapacity (readLocalLength s)) :=
  ⟨_, read_capacity_shape (view := ⟨0, s.sp, 0, s.readReg64 .x19⟩)
    image running pc aligned low high capacity rfl rfl⟩

def compare (s : State) (destination source : Reg) (value : Addr) : State :=
  let (result, flags) := AddWithCarry64 (s.readReg64 source) (~~~value) true
  ((s.writeReg64 destination result).setPState flags).advancePC

def after_fixed_header (s : State) : State := compare s (.gpr 6) (.gpr 6) 24

def after_compare_length (s : State) : State := compare s .xzr (.gpr 6) (s.readReg64 (.gpr 4))

private theorem fixed_leaves (base : Addr) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUBS (.gpr 6) (.gpr 6) 24 false) s =
      after_fixed_header s := by
  simp [Program.evalInst, execInstWithSvc, after_fixed_header, compare, evalAddSub,
    State.readReg, State.writeReg]

private theorem length_leaves (base : Addr) (s : State) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 4) .LSL 0) s =
      after_compare_length s := by
  simp [Program.evalInst, execInstWithSvc, after_compare_length, compare, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg]

private theorem carry_below (base : Addr) (s : State) (src dst : Reg) (value pc delta next : Addr)
    (wherePC : (compare s dst src value).pc = base + pc)
    (failure : pc + delta = 148) (success : pc + 4#64 = next) :
    (program base).evalInst (.bCond .CC delta) (compare s dst src value) =
      (compare s dst src value).setPC
        (if (s.readReg64 src).toNat < value.toNat then sizeRefusal base else base + next) := by
  let compared := compare s dst src value
  have pcValue : compared.pc = base + pc := wherePC
  have carry : compared.pstate.c = decide (value.toNat ≤ (s.readReg64 src).toNat) :=
    subtract_carry _ _
  change (program base).evalInst (.bCond .CC delta) compared =
    compared.setPC (if (s.readReg64 src).toNat < value.toNat then sizeRefusal base else base + next)
  by_cases small : (s.readReg64 src).toNat < value.toNat
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, pcValue, carry,
      small, Nat.not_le.mpr small, BitVec.add_assoc, failure, sizeRefusal]
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, State.advancePC,
      pcValue, carry, small, Nat.le_of_not_gt small, BitVec.add_assoc, success]

def fixedResult (base : Addr) (s : State) : State :=
  (after_fixed_header s).setPC
    (if (s.readReg64 (.gpr 6)).toNat < 24 then sizeRefusal base else base + 80#64)

def lengthResult (base : Addr) (s : State) : State :=
  (after_compare_length s).setPC
    (if (s.readReg64 (.gpr 6)).toNat < (s.readReg64 (.gpr 4)).toNat
      then sizeRefusal base else base + 88#64)

theorem fixed_guard_shape {base : Addr} {view : WrapperAddresses} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 72#64) :
    Shaped base view [18, 19] s (fixedResult base s) := by
  have sub := Shaped.one (view := view) ⟨18, by decide⟩ pc (by decide +kernel) image running (fixed_leaves base s) (by simp [memoryOperands])
  have next : (after_fixed_header s).pc = base + 76#64 := by
    simp [after_fixed_header, compare, State.advancePC, State.setPState, State.writeReg64,
      pc, BitVec.add_assoc]
  have br := Shaped.one (view := view) ⟨19, by decide⟩ next (by decide +kernel) image running
    (carry_below base s (.gpr 6) (.gpr 6) 24 76 72 80 next (by decide +kernel) (by decide +kernel))
    (by simp [memoryOperands])
  exact sub.append br

theorem fixed_guard {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 72#64) :
    ∃ trace, WrapperSteps base 2 trace s (fixedResult base s) :=
  ⟨_, fixed_guard_shape (view := ⟨0, 0, 0, 0⟩) image running pc⟩

theorem length_guard_shape {base : Addr} {view : WrapperAddresses} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 80#64) :
    Shaped base view [20, 21] s (lengthResult base s) := by
  have cmp := Shaped.one (view := view) ⟨20, by decide⟩ pc (by decide +kernel) image running (length_leaves base s) (by simp [memoryOperands])
  have next : (after_compare_length s).pc = base + 84#64 := by
    simp [after_compare_length, compare, State.advancePC, State.setPState, State.writeReg64,
      pc, BitVec.add_assoc]
  have br := Shaped.one (view := view) ⟨21, by decide⟩ next (by decide +kernel) image running
    (carry_below base s (.gpr 6) .xzr (s.readReg64 (.gpr 4)) 84 64 88 next
      (by decide +kernel) (by decide +kernel))
    (by simp [memoryOperands])
  exact cmp.append br

theorem length_guard {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 80#64) :
    ∃ trace, WrapperSteps base 2 trace s (lengthResult base s) :=
  ⟨_, length_guard_shape (view := ⟨0, 0, 0, 0⟩) image running pc⟩

theorem available_output (base : Addr) (s : State) (atLeast : 24 ≤ (s.readReg64 (.gpr 6)).toNat) :
    ((fixedResult base s).readReg64 (.gpr 6)).toNat = (s.readReg64 (.gpr 6)).toNat - 24 := by
  have result : (fixedResult base s).readReg64 (.gpr 6) = s.readReg64 (.gpr 6) - 24 := by
    simp [fixedResult, after_fixed_header, compare, State.setPC, State.setPState, State.advancePC,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    exact subtract_word (s.regs.regs 6#5) 24#64
  rw [result, BitVec.toNat_sub_of_le atLeast]
  rfl

end Snappy.Uncompress.ARM64
