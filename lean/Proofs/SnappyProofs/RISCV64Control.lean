import SnappyProofs.RISCV64Scalar

namespace SnappyProofs.RISCV64Scalar

open LeanRV64D LeanRV64D.Functions

/-- A compressed LI retires as Sail's immediate-add expansion at its original width. -/
theorem retire_C_LI (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s)
    (dest : Reg) (imm : BitVec 6) :
    let value := (imm.signExtend 12).signExtend 64
    RegisterRetires m 2 (.C_LI (imm, .Regidx dest)) ((s.put dest value).advance 2) := by
  dsimp only
  apply retire_expanded_register_write m s view 2 _ (.ITYPE (imm.signExtend 12, .Regidx 0, .Regidx dest, .ADDI))
  · rfl
  · have result := run_ITYPE _ s (view.next (s.advance 2).pc) dest 0 (imm.signExtend 12) .ADDI
    dsimp only at result
    have zeroAdd : (0 : Addr) + (imm.signExtend 12).signExtend 64 =
        (imm.signExtend 12).signExtend 64 := BitVec.zero_add _
    rw [reg_zero, zeroAdd] at result
    exact result

/-- The conditional branch retires to its selected public target. -/
theorem retire_BTYPE (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s)
    (x y : Reg) (imm : BitVec 13) (op : bop) (misaValue : Addr)
    (misa : m.regs.get? .misa = some misaValue) (compressed : _get_Misa_C misaValue = 1#1)
    (aligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    let target := if branchTaken op (s.reg x) (s.reg y) then s.pc + imm.signExtend 64
      else (s.advance 4).pc
    RegisterRetires m 4 (.BTYPE (imm, .Regidx y, .Regidx x, op)) {s with pc := target} := by
  let pc := (s.advance 4).pc
  let seeded := setNextPC m pc
  let branch := s.pc + imm.signExtend 64
  let taken := branchTaken op (s.reg x) (s.reg y)
  let changed := if taken then setNextPC seeded branch else seeded
  let target := if taken then branch else pc
  have keep := SystemRegistersAgree.setNextPC m pc
  have seededMisa : seeded.regs.get? .misa = some misaValue :=
    (keep .misa (by unfold IsSystemRegister; decide +kernel)).trans misa
  have action :
      (executeSupported (.BTYPE (imm, .Regidx y, .Regidx x, op))).run seeded =
        .ok (.Retire_Success ()) changed :=
    run_BTYPE seeded s (view.next pc) x y imm op misaValue aligned seededMisa compressed
  have nextPC : changed.regs.get? .nextPC = some target := by
    by_cases h : taken = true <;> simp [changed, target, seeded, h]
  have branchView : RegistersAgree changed s := by
    by_cases h : taken = true
    · simpa only [changed, h, ite_true] using (view.next pc).next branch
    · simpa only [changed, ite_eq_right h] using view.next pc
  have memory : changed.mem = m.mem := by
    by_cases h : taken = true <;> simp [changed, seeded, h]
  have system : SystemRegistersAgree m changed := by
    by_cases h : taken = true
    · simpa only [changed, h, ite_true] using keep.trans (SystemRegistersAgree.setNextPC seeded branch)
    · simpa only [changed, ite_eq_right h] using keep
  exact ⟨setPC changed target, run_retireScalar m changed s view 4 _ target action nextPC,
    branchView.setPC target, memory, system.trans (SystemRegistersAgree.setPC changed target)⟩

/-- Sail masks bit zero of the register-indirect target and performs no link
write when a compressed return expands to JALR with destination x0. -/
theorem retire_C_JR (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s)
    (source : Reg) (misaValue : Addr)
    (misa : m.regs.get? .misa = some misaValue) (compressed : _get_Misa_C misaValue = 1#1)
    (priv : m.regs.get? .cur_privilege = some .Machine) (security : m.regs.get? .mseccfg = some 0) :
    let target := s.reg source &&& ~~~(1 : Addr)
    RegisterRetires m 2 (.C_JR (.Regidx source)) {s with pc := target} := by
  let pc := (s.advance 2).pc
  let target := s.reg source &&& ~~~(1 : Addr)
  let seeded := setNextPC m pc
  let changed := setNextPC seeded target
  let expanded := instruction.JALR (0, .Regidx source, .Regidx 0)
  have system := SystemRegistersAgree.setNextPC m pc
  have seededMisa : seeded.regs.get? .misa = some misaValue :=
    (system .misa (by unfold IsSystemRegister; decide +kernel)).trans misa
  have seededPriv : seeded.regs.get? .cur_privilege = some .Machine :=
    (system .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans priv
  have seededSecurity : seeded.regs.get? .mseccfg = some 0 :=
    (system .mseccfg (by unfold IsSystemRegister; decide +kernel)).trans security
  have redirect : (executeSupported (.C_JR (.Regidx source))).run seeded =
      .ok (.ExecuteAs expanded) seeded := rfl
  have action : (executeSupported expanded).run seeded = .ok (.Retire_Success ()) changed := by
    have actual := run_JALR seeded s (view.next pc) 0 source 0 pc misaValue
      (lookup_setNextPC m pc) seededMisa compressed
      (zicfilp_disabled_in_machine seeded seededPriv seededSecurity)
    dsimp only at actual
    have addZero : (0 : BitVec 12).signExtend 64 = (0 : Addr) := rfl
    have addAfter : s.reg source + (0 : Addr) = s.reg source := BitVec.add_zero _
    rw [addZero, addAfter] at actual
    exact actual
  have execution := run_retireScalar_expanded m changed s view 2 _ expanded target redirect action
    (lookup_setNextPC seeded target)
  have postView := ((view.next pc).next target).setPC target
  have postSystem := system.trans ((SystemRegistersAgree.setNextPC seeded target).trans
    (SystemRegistersAgree.setPC changed target))
  exact ⟨setPC changed target, execution, postView, rfl, postSystem⟩

end SnappyProofs.RISCV64Scalar
