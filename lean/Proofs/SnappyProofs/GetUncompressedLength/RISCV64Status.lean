import SnappyProofs.GetUncompressedLength.RISCV64Result
import SnappyProofs.RISCV64Control

noncomputable section

namespace Snappy.GetUncompressedLength.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar

theorem retireBNEZ (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s)
    (misa : Addr) (mode : m.regs.get? .misa = some misa) (compressed : _get_Misa_C misa = 1#1)
    (aligned : Sail.BitVec.access (s.pc + (8 : BitVec 13).signExtend 64) 0 = 0#1) :
    let pc := if s.reg 10#5 = 0#64 then (s.advance 2).pc else s.pc + (8 : BitVec 13).signExtend 64
    RegisterRetires m 2 (.C_BNEZ (4, .Cregidx 2)) {s with pc := pc} := by
  let next := (s.advance 2).pc
  let seed := setNextPC m next
  let branch := s.pc + (8 : BitVec 13).signExtend 64
  let taken := branchTaken .BNE (s.reg 10) (s.reg 0)
  let selected := if taken then setNextPC seed branch else seed
  let result := if taken then branch else next
  let expanded := instruction.BTYPE (8, .Regidx 0, .Regidx 10, .BNE)
  have saved := SystemRegistersAgree.setNextPC m next
  have feature : seed.regs.get? .misa = some misa := (saved .misa (by unfold IsSystemRegister; decide +kernel)).trans mode
  have redirect : (executeSupported (.C_BNEZ (4, .Cregidx 2))).run seed = .ok (.ExecuteAs expanded) seed := rfl
  have branchStep : (executeSupported expanded).run seed = .ok (.Retire_Success ()) selected :=
    run_BTYPE seed s (view.next next) 10 0 8 .BNE misa aligned feature compressed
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

theorem wrapperStatus {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (atTest : cursor.cpu.pc = start.place.code + 44#64) :
    ∃ after : Cursor start, Step start.place.code start.place.readerBase
      (Snappy.ReadLength.RISCV64.site start.place.code 44 2) cursor.machine after.machine ∧
    after.cpu = { cursor.cpu with pc := start.place.code + if cursor.cpu.reg 10#5 = 0#64 then 46#64 else 52#64 } ∧
      after.memory = cursor.memory := by
  let site := reviewed 44
  have features := cursorProfile entry cursor
  have destination : cursor.cpu.pc + (8 : BitVec 13).signExtend 64 = start.place.code + BitVec.ofNat 64 52 := by
    rw [atTest, BitVec.add_assoc]
    rfl
  have ran := retireBNEZ cursor.machine cursor.cpu cursor.registers _ features.misaValue (by decide +kernel)
    (evenPC entry destination (by decide))
  obtain ⟨after, path, regs, mem⟩ := advanceRegister entry cursor (site := site) rfl atTest ran
  have event : observed cursor.cpu site = Snappy.ReadLength.RISCV64.site start.place.code 44 2 := by
    change Snappy.ReadLength.RISCV64.instructionFetch cursor.cpu.pc 2 ++ [] = _
    rw [atTest]
    rfl
  refine ⟨after, event ▸ path, ?_, mem⟩
  rw [regs]
  by_cases zero : cursor.cpu.reg 10#5 = 0#64
  · simp only [ite_eq_left zero]
    have next : (cursor.cpu.advance 2).pc = start.place.code + 46#64 := by
      change cursor.cpu.pc + 2#64 = _
      rw [atTest, BitVec.add_assoc]
      rfl
    exact congrArg (fun pc : Addr => (⟨pc, cursor.cpu.gprs⟩ : CPU)) next
  · simp only [ite_eq_right zero]
    exact congrArg (fun pc : Addr => {cursor.cpu with pc := pc}) destination

end Snappy.GetUncompressedLength.RISCV64
