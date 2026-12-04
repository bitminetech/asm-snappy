import SnappyProofs.ReadLength.RISCV64Byte
import SnappyProofs.ReadLength.RISCV64Transfer

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def bumpSlots : List Slot :=
  [(2, .C_ADDI (1, .Regidx 16)), (2, .C_LI (28, .Regidx 5))]

theorem bumpRun {m : RegisterMachine} {s : CPU} (regs : RegistersAgree m s) :
    ∃ t v, DecodedPath bumpSlots m t ∧ RegistersAgree t v ∧ t.mem = m.mem ∧
      SystemRegistersAgree m t ∧ v.pc = s.pc + 4#64 ∧ v.reg 5#5 = 28#64 ∧
      v.reg 16#5 = s.reg 16#5 + 1#64 ∧ v.reg 15#5 = s.reg 15#5 ∧
      v.reg 14#5 = s.reg 14#5 ∧ v.reg 17#5 = s.reg 17#5 ∧
      v.reg 12#5 = s.reg 12#5 ∧ v.reg 13#5 = s.reg 13#5 ∧
      v.reg 11#5 = s.reg 11#5 ∧ v.reg 1#5 = s.reg 1#5 := by
  let value := s.reg 16#5 + 1#64
  let a := afterWrite m s 2 16 value
  let av := afterWriteView s 2 16 value
  let b := afterWrite a av 2 5 28
  let bv := afterWriteView av 2 5 28
  have aAgree : RegistersAgree a av := afterWrite_agrees regs 2 16 value
  have bAgree : RegistersAgree b bv := afterWrite_agrees aAgree 2 5 28
  have first := retireAddImmediate m s regs 16#5 1
  have second := retireLoadImmediate a av aAgree 5 28
  have one : ((1 : BitVec 6).signExtend 12).signExtend 64 = 1#64 := by decide +kernel
  have thresh : ((28 : BitVec 6).signExtend 12).signExtend 64 = (28 : Addr) := by decide +kernel
  rw [one] at first
  rw [thresh] at second
  have mem := (afterWrite_mem a av 2 5 28).trans (afterWrite_mem m s 2 16 value)
  have system := (afterWrite_system m s 2 16 value).trans (afterWrite_system a av 2 5 28)
  refine ⟨b, bv, .step first (.step second (.refl _)), bAgree, mem, system, ?_⟩
  simp (config := { decide := true }) [bv, av, afterWriteView, CPU.reg, CPU.put, value, BitVec.add_assoc]

theorem advanceRun {m : RegisterMachine} {s : CPU} (regs : RegistersAgree m s)
    (misa : m.regs.get? .misa = some 0x800000000014112d)
    (aligned : Sail.BitVec.access (s.pc - 46#64) 0 = 0#1) :
    ∃ t v, DecodedPath [(2, .C_ADDI (7, .Regidx 15)), (2, .C_J (-24))] m t ∧
      RegistersAgree t v ∧ t.mem = m.mem ∧ SystemRegistersAgree m t ∧
      v.pc = s.pc - 46#64 ∧ v.reg 15#5 = s.reg 15#5 + 7#64 ∧
      v.reg 16#5 = s.reg 16#5 ∧ v.reg 14#5 = s.reg 14#5 ∧
      v.reg 12#5 = s.reg 12#5 ∧ v.reg 13#5 = s.reg 13#5 ∧
      v.reg 11#5 = s.reg 11#5 ∧ v.reg 1#5 = s.reg 1#5 := by
  let value := s.reg 15#5 + 7#64
  let a := afterWrite m s 2 15 value
  let av := afterWriteView s 2 15 value
  have agree : RegistersAgree a av := afterWrite_agrees regs 2 15 value
  have first := retireAddImmediate m s regs 15#5 7
  have inc : ((7 : BitVec 6).signExtend 12).signExtend 64 = 7#64 := by decide +kernel
  rw [inc] at first
  have env := afterWrite_system m s 2 15 value
  have isa := (env .misa (by unfold IsSystemRegister; decide +kernel)).trans misa
  have target : av.pc + (-48 : BitVec 21).signExtend 64 = s.pc - 46#64 := by
    simp [av, afterWriteView, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have second := retryRun agree isa (target.symm ▸ aligned)
  rw [target] at second
  let b := afterJump a av (s.pc - 46#64)
  let bv : CPU := { av with pc := s.pc - 46#64 }
  have kept := afterJump_keeps a av (s.pc - 46#64)
  refine ⟨b, bv, .step first second, afterJump_agrees agree _, kept.1.trans (afterWrite_mem _ _ _ _ _),
    env.trans kept.2, ?_⟩
  simp (config := { decide := true }) [bv, av, afterWriteView, CPU.reg, CPU.put, value]

end Snappy.ReadLength.RISCV64
