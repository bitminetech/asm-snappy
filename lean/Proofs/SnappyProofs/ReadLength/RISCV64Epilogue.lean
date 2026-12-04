import SnappyProofs.ReadLength.RISCV64Cursor

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def statusSlots (status : BitVec 6) : List Slot :=
  [(2, .C_LI (status, .Regidx 10)), (2, .C_JR (.Regidx 1))]

theorem statusRun (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s) (status : BitVec 6)
    (misa : m.regs.get? .misa = some 0x800000000014112d)
    (privilege : m.regs.get? .cur_privilege = some .Machine)
    (security : m.regs.get? .mseccfg = some 0) :
    ∃ t v, DecodedPath (statusSlots status) m t ∧ RegistersAgree t v ∧
      t.mem = m.mem ∧ SystemRegistersAgree m t ∧ v.pc = returnTarget s ∧
      v.reg 10#5 = (status.signExtend 12).signExtend 64 := by
  let value := (status.signExtend 12).signExtend 64
  let a := afterWrite m s 2 10 value
  let av := afterWriteView s 2 10 value
  let t := afterJump a av (returnTarget s)
  let v : CPU := { av with pc := returnTarget s }
  have aa : RegistersAgree a av := afterWrite_agrees regs 2 10 value
  have env := afterWrite_system m s 2 10 value
  have retained : returnTarget av = returnTarget s := by
    simp (config := { decide := true }) [returnTarget, av, afterWriteView, CPU.reg, CPU.put]
  have next := returnRun aa
    ((env .misa (by unfold IsSystemRegister; decide +kernel)).trans misa)
    ((env .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans privilege)
    ((env .mseccfg (by unfold IsSystemRegister; decide +kernel)).trans security)
  rw [retained] at next
  have mem := (afterJump_keeps a av (returnTarget s)).1.trans (afterWrite_mem m s 2 10 value)
  have system := env.trans (afterJump_keeps a av (returnTarget s)).2
  refine ⟨t, v, .step (retireLoadImmediate m s regs 10 status) next,
    afterJump_agrees aa _, mem, system, rfl, ?_⟩
  simp (config := { decide := true }) [v, av, afterWriteView, CPU.reg, CPU.put, value]

end Snappy.ReadLength.RISCV64
