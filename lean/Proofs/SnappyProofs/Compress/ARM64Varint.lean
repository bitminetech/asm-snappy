import SnappyProofs.Compress.ARM64Scalar
import SnappyProofs.Compress.ARM64Stack
import SnappyProofs.Compress.ARM64Schedule

namespace Snappy.Compress.ARM64

open Arm64

def blockCursorSlot (s : State) : Addr := s.sp + 96#64

def varintGroup (remaining : Addr) : UInt8 :=
  UInt8.ofNat (if remaining.toNat < 128 then remaining else remaining ||| 128#64).toNat

theorem varintGroup_natural (remaining : Addr) :
    varintGroup remaining = UInt8.ofNat
      (if remaining.toNat < 128 then remaining.toNat else remaining.toNat % 128 + 128) := by
  by_cases last : remaining.toNat < 128
  · simp [varintGroup, last]
  · simp only [varintGroup, last, ite_false]
    have digit : BitVec.ofNat 8 (remaining.toNat % 128 + 128) =
        (remaining.setWidth 7).zeroExtend 8 + 128#8 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth]
    have taken : (remaining ||| 128#64).setWidth 8 =
        (remaining.setWidth 7).zeroExtend 8 + 128#8 := by
      let digit := remaining.setWidth 7
      let hi := (remaining.setWidth 8).extractLsb' 7 1
      have split : remaining.setWidth 8 = hi ++ digit := by
        have halves := BitVec.eq_extractLsb'_append_extractLsb' (remaining.setWidth 8) 1 (by decide)
        simpa [hi, digit, ← BitVec.setWidth_eq_extractLsb' (by decide : 7 ≤ 8), BitVec.setWidth_setWidth] using halves
      have tag : (128#64).setWidth 8 = 1#1 ++ 0#7 := rfl
      rw [BitVec.setWidth_or, split, tag, BitVec.or_append, BitVec.or_zero]
      have high : hi ||| 1#1 = 1#1 := BitVec.or_allOnes
      rw [high]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_add, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 7 ≤ 8)]
      have fits := digit.isLt
      change 128 + digit.toNat = (digit.toNat + 128) % 256
      rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    apply UInt8.toBitVec_inj.mp
    change BitVec.ofNat 8 (remaining ||| 128#64).toNat = BitVec.ofNat 8 _
    rw [digit]
    exact taken

theorem replay_varint_decision {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 120#64) :
    ∃ finish trace, WrapperSteps base 2 trace s finish ∧
      finish.pc = (if (s.readReg64 .x12).toNat < 128 then base + 144#64 else base + 128#64) ∧
      finish.mem = s.mem ∧ finish.regs = s.regs ∧ finish.sp = s.sp ∧ finish.status = s.status ∧ trace = fetches base [120, 124] := by
  let a := compare s (s.readReg64 .x12) 128#64
  let finish := a.setPC (if (s.readReg64 .x12).toNat < 128 then base + 144#64 else base + 128#64)
  have branch : a.pc = base + 124#64 := by
    simp [a, compare, State.setPState, State.advancePC, pc, BitVec.add_assoc]
  have eval : (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x12 128 false) s = a := by
    simp [Program.evalInst, execInstWithSvc, execAddSubImm, a, compare, evalAddSub, State.readReg, State.writeReg, State.writeReg64]
  have first := WrapperSteps.oneAs ⟨30, by decide⟩ pc (by decide +kernel) image running eval
  have takeBranch : (program base).evalInst (.bCond .CC 20#64) a = finish := by
    have carry : a.pstate.c = decide (128 ≤ (s.readReg64 .x12).toNat) :=
      carryGE (s.readReg64 .x12) 128#64
    rw [eval_branch]
    by_cases small : (s.readReg64 .x12).toNat < 128
    · simp [finish, ConditionHolds, carry, small, Nat.not_le.mpr small, branch, BitVec.add_assoc]
    · simp [finish, ConditionHolds, carry, small, Nat.le_of_not_gt small, branch, BitVec.add_assoc]
  have second : WrapperSteps base 1 _ a finish :=
    WrapperSteps.oneAs ⟨31, by decide⟩ branch (by decide +kernel) image running takeBranch
  refine ⟨finish, _, first.append second, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp [instructionAccess, fetches, fetchAt, pc, branch]

private def storeGroup (s : State) (r : Reg) : State :=
  let address := s.readReg64 .x11
  assign (s.setMem (s.mem.writeSized .B8 address (s.readReg64 r))) .x11 (address + 1#64)

private theorem evalStoreGroup (base : Addr) (s : State) (r : Reg)
    (writable : s.mem.canWrite (s.readReg64 .x11) 1 = true) :
    (program base).evalInst (.str .B8 r (.PostIndex .x11 1#64)) s = storeGroup s r := by
  change s.mem.canWrite (s.regs.regs 11#5) 1 = true at writable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg64, State.setMem, State.advancePC,
    RegFile.read, RegFile.write, MemWidth.bytes, writable, storeGroup, assign]

theorem replay_varint_last {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 144#64)
    (writable : s.mem.canWrite (s.readReg64 .x11) 1 = true) :
    ∃ finish trace, WrapperSteps base 1 trace s finish ∧ finish.pc = base + 148#64 ∧
      finish.readReg64 .x11 = s.readReg64 .x11 + 1#64 ∧
      finish.mem = s.mem.writeSized .B8 (s.readReg64 .x11) (s.readReg64 .x12) ∧
      finish.sp = s.sp ∧ finish.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 11#5 → finish.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
      trace = [fetchAt base 144, writesAt (s.readReg64 .x11) 1] := by
  let finish := storeGroup s .x12
  have path := WrapperSteps.oneAs ⟨36, by decide⟩ pc (by decide +kernel) image running (evalStoreGroup base s .x12 writable)
  refine ⟨finish, _, path, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · simp [finish, storeGroup, assignPC, State.setMem, pc, BitVec.add_assoc]
  · simp [finish, storeGroup, assign, State.setMem, State.advancePC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  · intro i other
    exact assignOther (s.setMem (s.mem.writeSized .B8 (s.readReg64 .x11) (s.readReg64 .x12))) _ other
  · simp [instructionAccess, evalAddrMode, fetchAt, writesAt, pc]

theorem replay_varint_more {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 128#64)
    (writable : s.mem.canWrite (s.readReg64 .x11) 1 = true)
    (afterWrite : Loaded base (s.mem.writeSized .B8 (s.readReg64 .x11) (s.readReg64 .x12 ||| 128#64))) :
    ∃ finish trace, WrapperSteps base 4 trace s finish ∧ finish.pc = base + 120#64 ∧
      finish.readReg64 .x11 = s.readReg64 .x11 + 1#64 ∧
      finish.readReg64 .x12 = s.readReg64 .x12 >>> 7 ∧
      finish.mem = s.mem.writeSized .B8 (s.readReg64 .x11) (s.readReg64 .x12 ||| 128#64) ∧
      finish.sp = s.sp ∧ finish.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 →
        finish.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
      trace = [fetchAt base 128, fetchAt base 132, writesAt (s.readReg64 .x11) 1, fetchAt base 136, fetchAt base 140] := by
  let value := s.readReg64 .x12 ||| 128#64
  let a := assign s .x13 value
  let b := storeGroup a .x13
  let c := assign b .x12 (s.readReg64 .x12 >>> 7)
  let finish := c.setPC (base + 120#64)
  have pcA : a.pc = base + 132#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have pcB : b.pc = base + 136#64 := by simp [b, storeGroup, assignPC, State.setMem, pcA, BitVec.add_assoc]
  have pcC : c.pc = base + 140#64 := by rw [assignPC, pcB, BitVec.add_assoc]; rfl
  have writes : b.mem = s.mem.writeSized .B8 (s.readReg64 .x11) value := by
    simp [b, storeGroup, a, assign, State.setMem, State.advancePC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  have shifts : b.readReg64 .x12 = s.readReg64 .x12 := by
    simp [b, storeGroup, a, assign, State.setMem, State.advancePC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  have first := WrapperSteps.oneAs ⟨32, by decide⟩ pc (by decide +kernel) image running
    (show (program base).evalInst (.logicalImm .W64 .ORR .x13 .x12 128#64) s = a by
      simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg,
        a, assign, value])
  have canWrite : a.mem.canWrite (a.readReg64 .x11) 1 = true := by
    change s.mem.canWrite ((assign s (.gpr 13) value).readReg64 (.gpr 11)) 1 = true
    rw [assignOther s value (by decide)]
    exact writable
  have second := WrapperSteps.oneAs ⟨33, by decide⟩ pcA (by decide +kernel) image running
    (evalStoreGroup base a .x13 canWrite)
  have third := WrapperSteps.oneAs ⟨34, by decide⟩ pcB (by decide +kernel) (writes ▸ afterWrite) running
    (show (program base).evalInst (.bitfield .W64 .UBFM .x12 .x12 7 63) b = c by
      have field (old count : Addr) : evalBitfield .W64 .UBFM old count 7 63 = count >>> 7 := rfl
      simp [Program.evalInst, execInstWithSvc, execBitfield, field, assign, State.readReg, State.writeReg, c, shifts])
  have fourth := WrapperSteps.oneAs ⟨35, by decide⟩ pcC (by decide +kernel) (writes ▸ afterWrite) running
    (show (program base).evalInst (.b (-20)) c = finish by
      simp [Program.evalInst, execInstWithSvc, finish, pcC, BitVec.add_assoc])
  refine ⟨finish, _, ((first.append second).append third).append fourth, rfl, ?_, ?_, writes, rfl, rfl, ?_, ?_⟩
  · simp [finish, c, b, a, assign, storeGroup, State.setPC, State.setMem, State.advancePC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · simp [finish, c, assign, State.setPC, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · intro i cursor count tag
    rw [show finish.readReg64 (.gpr i) = c.readReg64 (.gpr i) from rfl,
      show c.readReg64 (.gpr i) = b.readReg64 (.gpr i) from assignOther b _ count,
      show b.readReg64 (.gpr i) = a.readReg64 (.gpr i) from
        assignOther (a.setMem (a.mem.writeSized .B8 (a.readReg64 .x11) (a.readReg64 .x13))) _ cursor]
    exact assignOther s _ tag
  · have cursor : a.readReg64 .x11 = s.readReg64 .x11 := assignOther s _ (by decide)
    simp [instructionAccess, evalAddrMode, fetchAt, writesAt, pc, pcA, pcB, pcC, cursor]

theorem replay_cursor_slot {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 148#64) (aligned : s.spAligned = true)
    (writable : s.mem.canWrite (blockCursorSlot s) 8 = true) :
    ∃ finish trace, WrapperSteps base 1 trace s finish ∧ finish.pc = base + 152#64 ∧
      finish.mem = s.mem.write64 (blockCursorSlot s) (s.readReg64 .x11) ∧
      finish.sp = s.sp ∧ finish.status = s.status ∧ finish.regs = s.regs ∧
      trace = [fetchAt base 148, writesAt (blockCursorSlot s) 8] := by
  let finish := (s.setMem (s.mem.write64 (blockCursorSlot s) (s.readReg64 .x11))).advancePC
  have stored : (program base).evalInst (.str .X64 .x11 (.Offset .sp 96#64)) s = finish := by
    simp [Program.evalInst, execInstWithSvc, evalAddrMode, AddrMode.baseReg, checkAddrSPAligned,
      checkRegSPAligned, finish, blockCursorSlot, aligned, Memory.writeSized, MemWidth.bytes,
      State.readReg64, show s.mem.canWrite (s.sp + 96#64) 8 = true from writable]
  have path := WrapperSteps.oneAs ⟨37, by decide⟩ pc (by decide +kernel) image running stored
  refine ⟨finish, _, path, by simp [finish, State.setMem, State.advancePC, pc, BitVec.add_assoc], rfl, rfl, rfl, rfl, ?_⟩
  simp [instructionAccess, evalAddrMode, fetchAt, writesAt, blockCursorSlot, State.readReg64, pc]

end Snappy.Compress.ARM64
