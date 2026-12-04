import SnappyProofs.ReadLength.RISCV64Cursor

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def pcEven (pc : Addr) : Prop := Sail.BitVec.access pc 0 = 0#1

def rangeSlot : Slot := (4, .BTYPE (60, .Regidx 13, .Regidx 16, .BGEU))
def fifthSlot : Slot := (4, .BTYPE (10, .Regidx 5, .Regidx 15, .BNE))

def bytePrefixSlots : List Slot :=
  [rangeSlot, addAddressSlot, loadByteSlot] ++ bumpSlots ++ [fifthSlot]

/-- When the cursor is inside the declared input, the prefix of one
decoder-group iteration retires the exact range branch, byte read,
cursor increment, and fifth-group decision. -/
theorem bytePrefixRun (m : RegisterMachine) (s : CPU) (memory : Memory)
    (regs : RegistersAgree m s) (ram : RAMAgrees memory m)
    (misa : m.regs.get? .misa = some 0x800000000014112d)
    (within : (s.reg 16#5).toNat < (s.reg 13#5).toNat)
    (rangeAligned : pcEven (s.pc + 60#64)) (fifthAligned : pcEven (s.pc + 26#64))
    (readable : ∀ t, t.mem = m.mem → SystemRegistersAgree m t →
      let v := branchView s 16 13 60 .BGEU
      ReadGrant memory (seeded (addressState t v) (addressView v) 4) (byteAddress s) 1) :
    ∃ t v, DecodedPath bytePrefixSlots m t ∧ RegistersAgree t v ∧ t.mem = m.mem ∧
      SystemRegistersAgree m t ∧ v.pc = (if s.reg 15#5 = 28#64 then s.pc + 20#64 else s.pc + 26#64) ∧
      v.reg 17#5 = byteValue memory s ∧ v.reg 14#5 = s.reg 14#5 ∧
      v.reg 15#5 = s.reg 15#5 ∧ v.reg 16#5 = s.reg 16#5 + 1#64 ∧
      v.reg 12#5 = s.reg 12#5 ∧ v.reg 13#5 = s.reg 13#5 ∧
      v.reg 11#5 = s.reg 11#5 ∧ v.reg 1#5 = s.reg 1#5 := by
  have delta : (60 : BitVec 13).signExtend 64 = 60#64 := by decide +kernel
  obtain ⟨checked, range, checkedRegs, checkedMem, checkedEnv⟩ :=
    branchRun regs 16 13 60 .BGEU (delta.symm ▸ rangeAligned) misa
  let cv := branchView s 16 13 60 .BGEU
  have checkedPC : cv.pc = s.pc + 4#64 := by
    change (branchView s 16 13 60 .BGEU).pc = _
    rw [boundsPC, ite_eq_left within]
  have checkedRam : RAMAgrees memory checked := by
    intro a h
    rw [checkedMem]
    exact ram a h
  have address : byteAddress cv = byteAddress s := rfl
  have allowed := readable checked checkedMem checkedEnv
  rw [← address] at allowed
  obtain ⟨b, bv, bytePath, byteRegs, byteMem, byteEnv, bp, b17, b14, b15, b16, b12, b13, b11, b1⟩ :=
    readByteRun checked cv memory checkedRegs checkedRam allowed
  obtain ⟨c, av, inc, cRegs, cMem, cEnv, ap, a5, a16, a15, a14, a17, a12, a13, a11, a1⟩ := bumpRun byteRegs
  have env := checkedEnv.trans (byteEnv.trans cEnv)
  have cIsa := (env .misa (by unfold IsSystemRegister; decide +kernel)).trans misa
  have cPC : av.pc = s.pc + 16#64 := by
    rw [ap, bp, checkedPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have target : av.pc + (10 : BitVec 13).signExtend 64 = s.pc + 26#64 := by
    rw [cPC, BitVec.add_assoc]
    rfl
  obtain ⟨t, fifthPath, tRegs, tMem, tEnv⟩ := branchRun cRegs 15 5 10 .BNE (target.symm ▸ fifthAligned) cIsa
  let v := branchView av 15 5 10 .BNE
  have fifth : v.pc = (if s.reg 15#5 = 28#64 then s.pc + 20#64 else s.pc + 26#64) := by
    change (branchView av 15 5 10 .BNE).pc = _
    rw [fifthPC av a5, a15, b15, cPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  refine ⟨t, v, ?_, tRegs, tMem.trans (cMem.trans (byteMem.trans checkedMem)), env.trans tEnv, fifth,
    ?_, a14.trans b14, a15.trans b15, ?_, a12.trans b12, a13.trans b13, a11.trans b11, a1.trans b1⟩
  · exact (((range.append bytePath).append inc).append fifthPath)
  · change av.reg 17#5 = _
    rw [a17, b17, byteValue, address]
    rfl
  · change av.reg 16#5 = _
    rw [a16, b16]
    rfl

end Snappy.ReadLength.RISCV64
