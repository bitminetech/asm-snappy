import SnappyProofs.Uncompress.RISCV64Words
import SnappyProofs.ReadLength.RISCV64ScalarSteps
import SnappyProofs.RISCV64Control

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (retireBranch afterBranch afterBranchView afterBranch_agrees afterBranch_mem afterBranch_system)
open Snappy.Crc32c.RISCV64 (Site)

theorem retireBNEZAt (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s)
    (misa : Addr) (mode : m.regs.get? .misa = some misa) (compressed : _get_Misa_C misa = 1#1)
    (imm : BitVec 8)
    (expand : (executeSupported (.C_BNEZ (imm, .Cregidx 2))).run (setNextPC m (s.advance 2).pc) =
      .ok (.ExecuteAs (.BTYPE ((imm ++ 0#1).signExtend 13, .Regidx 0, .Regidx 10, .BNE)))
        (setNextPC m (s.advance 2).pc))
    (aligned : Sail.BitVec.access (s.pc + ((imm ++ 0#1).signExtend 13).signExtend 64) 0 = 0#1) :
    let pc := if s.reg 10#5 = 0#64 then (s.advance 2).pc else s.pc + ((imm ++ 0#1).signExtend 13).signExtend 64
    RegisterRetires m 2 (.C_BNEZ (imm, .Cregidx 2)) {s with pc := pc} := by
  let next := (s.advance 2).pc
  let seed := setNextPC m next
  let branch := s.pc + ((imm ++ 0#1).signExtend 13).signExtend 64
  let taken := branchTaken .BNE (s.reg 10) (s.reg 0)
  let selected := if taken then setNextPC seed branch else seed
  let result := if taken then branch else next
  let expanded := instruction.BTYPE ((imm ++ 0#1).signExtend 13, .Regidx 0, .Regidx 10, .BNE)
  have saved := SystemRegistersAgree.setNextPC m next
  have feature : seed.regs.get? .misa = some misa := (saved .misa (by unfold IsSystemRegister; decide +kernel)).trans mode
  have redirect : (executeSupported (.C_BNEZ (imm, .Cregidx 2))).run seed = .ok (.ExecuteAs expanded) seed := expand
  have branchStep : (executeSupported expanded).run seed = .ok (.Retire_Success ()) selected :=
    run_BTYPE seed s (view.next next) 10 0 ((imm ++ 0#1).signExtend 13) .BNE misa aligned feature compressed
  have target : selected.regs.get? .nextPC = some result := by
    by_cases yes : taken = true <;> simp [selected, result, seed, yes]
  have registers : RegistersAgree selected s := by
    by_cases yes : taken = true
    · simpa only [selected, yes, ite_true] using (view.next next).next branch
    · simpa only [selected, ite_eq_right yes] using view.next next
  have ram : selected.mem = m.mem := by by_cases yes : taken = true <;> simp [selected, seed, yes]
  have system : SystemRegistersAgree m selected := by
    by_cases yes : taken = true
    · simpa only [selected, yes, ite_true] using saved.trans (SystemRegistersAgree.setNextPC seed branch)
    · simpa only [selected, ite_eq_right yes] using saved
  have targetPC : result = if s.reg 10#5 = 0#64 then next else branch := by
    have zeroRegister : s.reg 0#5 = 0#64 := reg_zero s
    simp [result, taken, branchTaken, zeroRegister]
  have registerView := registers.setPC result
  exact ⟨setPC selected result,
    run_retireScalar_expanded m selected s view 2 _ expanded result redirect branchStep target,
    ⟨registerView.pc.trans (congrArg some targetPC), registerView.gprs⟩,
    ram, system.trans (SystemRegistersAgree.setPC selected result)⟩

theorem branchAt {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {site : Site} (located : siteAt site.1 = some site)
    (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (left right : Reg) (imm : BitVec 13) (op : bop)
    (encoding : site.2.1.bytes.length = 4 ∧ site.2.2 = .BTYPE (imm, .Regidx right, .Regidx left, op))
    (aligned : Sail.BitVec.access (cursor.cpu.pc + imm.signExtend 64) 0 = 0#1) :
    ∃ after : Cursor start, Step start.place.code (observed cursor.cpu site) cursor.machine after.machine ∧
      after.cpu = afterBranchView cursor.cpu (branchTaken op (cursor.cpu.reg left) (cursor.cpu.reg right))
        (imm.signExtend 64) ∧ after.memory = cursor.memory := by
  have features := cursorProfile entry cursor
  have enabled := (SystemRegistersAgree.setNextPC cursor.machine (cursor.cpu.pc + 4#64)
    .misa (by unfold IsSystemRegister; decide +kernel)).trans features.misaValue
  have run := retireBranch cursor.machine cursor.cpu cursor.registers left right imm op _ aligned enabled (by decide +kernel)
  refine advanceRegister entry cursor located pc ?_ (fun _ _ => rfl)
  rw [encoding.1, encoding.2]
  exact ⟨_, run, afterBranch_agrees cursor.registers _ _, afterBranch_mem _ _ _ _, afterBranch_system _ _ _ _⟩

end Snappy.Uncompress.RISCV64
