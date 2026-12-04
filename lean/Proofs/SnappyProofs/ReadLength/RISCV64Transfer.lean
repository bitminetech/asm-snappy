import SnappyProofs.ReadLength.RISCV64Arithmetic

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def afterJump (m : RegisterMachine) (s : CPU) (target : Addr) : RegisterMachine :=
  setPC (setNextPC (setNextPC m (s.pc + BitVec.ofNat 64 2)) target) target

theorem afterJump_agrees {m : RegisterMachine} {s : CPU} (regs : RegistersAgree m s) (target : Addr) :
    RegistersAgree (afterJump m s target) { s with pc := target } :=
  ((regs.next _).next _).setPC _

theorem afterJump_keeps (m : RegisterMachine) (s : CPU) (target : Addr) :
    (afterJump m s target).mem = m.mem ∧ SystemRegistersAgree m (afterJump m s target) :=
  ⟨rfl, (SystemRegistersAgree.setNextPC m _).trans
    ((SystemRegistersAgree.setNextPC _ _).trans (SystemRegistersAgree.setPC _ _))⟩

theorem retryRun {m : RegisterMachine} {s : CPU} (regs : RegistersAgree m s)
    (misa : m.regs.get? .misa = some 0x800000000014112d)
    (aligned : Sail.BitVec.access (s.pc + (-48 : BitVec 21).signExtend 64) 0 = 0#1) :
    DecodedPath [(2, .C_J (-24))] m (afterJump m s (s.pc + (-48 : BitVec 21).signExtend 64)) := by
  let next := s.pc + BitVec.ofNat 64 2
  let target := s.pc + (-48 : BitVec 21).signExtend 64
  let seeded := setNextPC m next
  have link : seeded.regs.get? .nextPC = some next := by simp [seeded, setNextPC]
  have feature := SystemRegistersAgree.setNextPC m next .misa (by unfold IsSystemRegister; decide +kernel)
  have action := run_JAL_zero seeded s (regs.next next) (-48) next 0x800000000014112d link aligned
    (feature.trans misa) (by decide +kernel)
  have nextPC : (setNextPC seeded target).regs.get? .nextPC = some target := by simp [setNextPC]
  have expansion : (executeSupported (.C_J (-24))).run seeded =
      .ok (.ExecuteAs (.JAL (-48, .Regidx 0))) seeded := rfl
  exact .step (run_retireScalar_expanded _ _ _ regs 2 _ _ target expansion action nextPC) (.refl _)

def returnTarget (s : CPU) : Addr := s.reg 1#5 &&& ~~~(1 : Addr)

theorem returnRun {m : RegisterMachine} {s : CPU} (regs : RegistersAgree m s)
    (misa : m.regs.get? .misa = some 0x800000000014112d)
    (privilege : m.regs.get? .cur_privilege = some .Machine)
    (security : m.regs.get? .mseccfg = some 0) :
    DecodedPath [(2, .C_JR (.Regidx 1))] m (afterJump m s (returnTarget s)) := by
  let next := s.pc + BitVec.ofNat 64 2
  let seeded := setNextPC m next
  have link : seeded.regs.get? .nextPC = some next := by simp [seeded, setNextPC]
  have feature := SystemRegistersAgree.setNextPC m next .misa (by unfold IsSystemRegister; decide +kernel)
  have priv := SystemRegistersAgree.setNextPC m next .cur_privilege (by unfold IsSystemRegister; decide +kernel)
  have sec := SystemRegistersAgree.setNextPC m next .mseccfg (by unfold IsSystemRegister; decide +kernel)
  have landing := zicfilp_disabled_in_machine seeded (priv.trans privilege) (sec.trans security)
  have action := run_JALR seeded s (regs.next next) 0 1 0 next 0x800000000014112d link
    (feature.trans misa) (by decide +kernel) landing
  dsimp only at action
  have zero : (0 : BitVec 12).signExtend 64 = 0#64 := by decide +kernel
  rw [zero, BitVec.add_zero] at action
  have unchanged : writeGpr (setNextPC seeded (returnTarget s)) 0 next =
      setNextPC seeded (returnTarget s) := rfl
  change (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run seeded =
    .ok (.Retire_Success ()) (writeGpr (setNextPC seeded (returnTarget s)) 0 next) at action
  rw [unchanged] at action
  have nextPC : (setNextPC seeded (returnTarget s)).regs.get? .nextPC = some (returnTarget s) := by
    simp [setNextPC]
  have expansion : (executeSupported (.C_JR (.Regidx 1))).run seeded =
      .ok (.ExecuteAs (.JALR (0, .Regidx 1, .Regidx 0))) seeded := rfl
  exact .step (run_retireScalar_expanded _ _ _ regs 2 _ _ _ expansion action nextPC) (.refl _)

end Snappy.ReadLength.RISCV64
