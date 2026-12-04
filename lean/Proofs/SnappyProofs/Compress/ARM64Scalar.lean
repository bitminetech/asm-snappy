import SnappyProofs.Compress.ARM64Machine
import SnappyProofs.FrameCompressSize.ARM64

namespace Snappy.Compress.ARM64

open Arm64
open Snappy.FrameCompressSize.ARM64 (model_add_result)

def assign (s : State) (r : Reg) (value : Addr) : State :=
  (s.writeReg64 r value).advancePC

theorem assignPC (s : State) (r : Reg) (value : Addr) : (assign s r value).pc = s.pc + 4#64 := rfl

theorem assignOther (s : State) {read destination : BitVec 5} (value : Addr) (different : read ≠ destination) :
    (assign s (.gpr destination) value).readReg64 (.gpr read) = s.readReg64 (.gpr read) := by
  by_cases zero : destination = 31#5
  · simp [assign, State.writeReg64, State.advancePC, State.readReg64, RegFile.read, zero]
  · simp [assign, State.writeReg64, State.advancePC, State.readReg64, RegFile.read, RegFile.write, zero, different]

theorem eval_move (base : Addr) (s : State) (target source : Reg) :
    (program base).evalInst (.logicalShift .W64 .ORR target .xzr source .LSL 0) s =
      assign s target (s.readReg64 source) := by
  simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.readReg, State.writeReg, State.readReg64, assign]

theorem eval_constant (base : Addr) (s : State) (target : Reg) (imm : BitVec 16) (shift : Nat) :
    (program base).evalInst (.moveWide .W64 .MOVZ target imm shift) s =
      assign s target (imm.zeroExtend 64 <<< shift) := by
  simp [Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg, assign]

theorem eval_add (base : Addr) (s : State) (target a b : Reg) (shift : ShiftType) (amount : Nat) :
    (program base).evalInst (.addSubShift .W64 .ADD target a b shift amount) s =
      assign s target (s.readReg64 a + shift64 (s.readReg64 b) shift amount) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, State.readReg, State.writeReg,
    model_add_result, assign]

theorem eval_add_imm (base : Addr) (s : State) (target source : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD target source imm false) s =
      assign s target (s.readReg64 source + imm.zeroExtend 64) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg, State.readReg64, model_add_result, assign]

theorem eval_load (base : Addr) (s : State) (target source : Reg) (offset : Addr)
    (aligned : source = .sp → s.spAligned = true)
    (readable : s.mem.canRead (s.readReg64 source + offset) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false target (.Offset source offset)) s =
      assign s target (s.mem.read64 (s.readReg64 source + offset)) := by
  cases source <;>
    simp_all [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, State.readReg64, State.writeReg, Memory.readSized, MemWidth.bytes, assign]

theorem eval_sub_result (left right : Addr) :
    (AddWithCarry64 left (~~~right) true).1 = left - right := by
  simp [AddWithCarry64, BitVec.truncate_eq_setWidth, BitVec.setWidth_add,
    BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_comm]
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) left, BitVec.add_assoc]

theorem eval_sub (base : Addr) (s : State) (target left right : Reg) :
    (program base).evalInst (.addSubShift .W64 .SUB target left right .LSL 0) s =
      assign s target (s.readReg64 left - s.readReg64 right) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, eval_sub_result, assign]

def compare (s : State) (left right : Addr) : State :=
  (s.setPState (AddWithCarry64 left (~~~right) true).2).advancePC

theorem eval_cmp (base : Addr) (s : State) (left right : Reg) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr left right .LSL 0) s =
      compare s (s.readReg64 left) (s.readReg64 right) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, compare]

theorem carryGE (left right : BitVec 64) :
    (AddWithCarry64 left (~~~right) true).2.c = decide (right.toNat ≤ left.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [AddWithCarry64, ite_true, BitVec.msb_eq_decide, BitVec.toNat_add,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65),
    BitVec.toNat_not, BitVec.toNat_ofNat, decide_eq_true_eq]
  have l := left.isLt
  have r := right.isLt
  have sumBound : 2 ^ 64 - 1 - right.toNat + left.toNat < 2 ^ 65 := by omega
  have withCarryBound : 1 + (2 ^ 64 - 1 - right.toNat + left.toNat) < 2 ^ 65 := by omega
  rw [Nat.mod_eq_of_lt sumBound, Nat.mod_eq_of_lt withCarryBound]
  omega

theorem eval_branch (base : Addr) (s : State) (cond : CondCode) (disp : Addr) :
    (program base).evalInst (.bCond cond disp) s =
      s.setPC (if ConditionHolds cond s.pstate then s.pc + disp else s.pc + 4#64) := by
  by_cases taken : ConditionHolds cond s.pstate = true <;>
    simp [Program.evalInst, execInstWithSvc, taken, State.setPC, State.advancePC]

end Snappy.Compress.ARM64
