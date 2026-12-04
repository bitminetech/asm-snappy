import SnappyProofs.CompressSize.RISCV64Finish

namespace Snappy.CompressSize.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

structure SizingEntry (m : RegisterMachine) (s : CPU) (memory : Memory) : Prop where
  view : RegistersAgree m s
  ram : RAMAgrees memory m
  profile : DecodeProfile m
  bare : BareMachine m
  code : CallCode m memory s.pc
  header : CountLoadGrant m s memory
  output : ∀ later cpu, SystemRegistersAgree m later → outputAddress cpu = outputAddress s →
    SizeStoreGrant later cpu memory
  outputSeparate : CodeOutputDisjoint s.pc (outputAddress s)
  returnAligned : (s.reg 1).getLsbD 0 = false

/-- The finite linked path selected by the public count. -/
noncomputable def linkedSites (memory : Memory) (s : CPU) : List Site :=
  imagePrefix ++ if 2 ^ 32 ≤ (countWord memory s).toNat then imageRefusal
    else imageArithmetic ++ imageStore ++ imageSuccess

theorem linkedSites_bound (memory : Memory) (s : CPU) : (linkedSites memory s).length ≤ 20 := by
  unfold linkedSites
  split <;> decide

def PreservedRegisters (initial : CPU) (final : RegisterMachine) : Prop :=
  ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 10 → r ≠ 12 →
    readGpr final r = some (initial.reg r)

def MemoryFootprint (initial final : RegisterMachine) (output : Addr) : Prop :=
  ∀ address, (∀ i < 8, address ≠ output.toNat + i) →
    final.mem.get? address = initial.mem.get? address

def resizedMemory (initial : RegisterMachine) (output value : Addr) :=
  (putByteList initial (storeBytes (n := 8) output value)).mem

def ReferenceResult (m : RegisterMachine) (s : CPU) (memory : Memory) (final : RegisterMachine) : Prop :=
  match SnappyReference.compressSize (countWord memory s).toNat with
  | .error refusal => readGpr final 10 = some (BitVec.ofNat 64 refusal.status) ∧ final.mem = m.mem
  | .ok size => readGpr final 10 = some 0 ∧
    final.mem = resizedMemory m (outputAddress s) (BitVec.ofNat 64 size)

private theorem returnCPU_value (s : CPU) (imm : BitVec 6) :
    (returnCPU s imm).reg 10 = (imm.signExtend 12).signExtend 64 := by
  simp [returnCPU, CPU.put, CPU.reg]

private theorem returnCPU_keeps (s : CPU) (imm : BitVec 6) (r : Reg) (kept : r ≠ 10) :
    (returnCPU s imm).reg r = s.reg r := by
  have notTen : r ≠ 10#5 := kept
  simp [returnCPU, CPU.put, CPU.reg, notTen]

private theorem mask_return (address : Addr) (aligned : address.getLsbD 0 = false) :
    address &&& ~~~(1#64) = address := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i bound
  have inRange : decide (i < 64) = true := decide_eq_true bound
  have positive : decide (0 < 64) = true := by decide
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one, inRange, positive,
    Bool.true_and]
  by_cases atZero : i = 0
  · subst i
    simp only [aligned, decide_true, Bool.not_true, Bool.false_and]
  · have aboveZero : decide (i = 0) = false := decide_eq_false_iff_not.mpr atZero
    rw [aboveZero, Bool.not_false, Bool.and_true]

private theorem putByteList_same_memory (bytes : List (Nat × BitVec 8))
    (left right : RegisterMachine) (same : left.mem = right.mem) :
    (putByteList left bytes).mem = (putByteList right bytes).mem := by
  induction bytes generalizing left right with
  | nil => exact same
  | cons first rest ih =>
    obtain ⟨address, byte⟩ := first
    change (putByteList {left with mem := left.mem.insert address byte} rest).mem =
      (putByteList {right with mem := right.mem.insert address byte} rest).mem
    apply ih
    rw [same]

private theorem returnCPU_target (s : CPU) (imm : BitVec 6) :
    (returnCPU s imm).pc = s.reg 1 &&& ~~~(1 : Addr) := rfl

private theorem advance_reg (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

def resultMemory (memory : Memory) (s : CPU) : Memory :=
  let count := countWord memory s
  if 2 ^ 32 ≤ count.toNat then memory else
    memory.write64 (outputAddress s) (count / 6 + count + 56)

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
/-- A complete call executes the linked fetch schedule, returns through the
caller link register and has exactly the portable sizing result. -/
theorem run_fetched_call_with_view (m : RegisterMachine) (s : CPU) (memory : Memory)
    (entry : SizingEntry m s memory) :
    ∃ final, FetchedRun s.pc m (linkedSites memory s) final ∧ ReferenceResult m s memory final ∧
      final.regs.get? .PC = some (s.reg 1) ∧ PreservedRegisters s final ∧
      MemoryFootprint m final (outputAddress s) ∧ SystemRegistersAgree m final ∧
      ∃ cpu, RegistersAgree final cpu ∧ RAMAgrees (resultMemory memory s) final := by
  let count := countWord memory s
  let setup := setupView memory s
  obtain ⟨started, prefixRun, layout, held, system⟩ :=
    run_fetched_setup m s memory entry.view entry.ram entry.header entry.profile entry.bare entry.code
  have setupRAM : RAMAgrees memory started := by
    intro address mapped
    rw [held]
    exact entry.ram address mapped
  have retAddress := mask_return (s.reg 1) entry.returnAligned
  have setupRA : setup.reg 1 = s.reg 1 := setup_preserves memory s 1 (by decide) (by decide)
  by_cases large : 2 ^ 32 ≤ count.toNat
  · have around : setup.pc = s.pc + 58#64 := by simp only [setup, setupView, count, large, ite_true, ite_false]
    obtain ⟨final, tail, resultView, unchanged, stateAfter⟩ :=
      run_fetched_refusal m started setup memory s.pc entry.code entry.profile entry.bare
        layout system setupRAM around
    have mem : final.mem = m.mem := unchanged.trans held
    have status : readGpr final 10 = some 3 := by
      rw [resultView.gprs, returnCPU_value]
      try rfl
    have returns : final.regs.get? .PC = some (s.reg 1) := by
      rw [resultView.pc]
      change some (setup.reg 1 &&& ~~~(1#64)) = _
      rw [setupRA, retAddress]
    refine ⟨final, ?_, ?_, returns, ?_, fun address _ => congrArg (fun m => m.get? address) mem,
      system.trans stateAfter, _, resultView, ?_⟩
    · simpa only [linkedSites, count, large, ite_true, ite_false] using prefixRun.append tail
    · unfold ReferenceResult
      rw [reference_refused large]
      exact ⟨status, mem⟩
    · intro r t0 t1 a0 a2
      rw [resultView.gprs, returnCPU_keeps _ _ _ a0, setup_preserves memory s r t0 a2]
    · intro address mapped
      have memoryResult : resultMemory memory s = memory := by
        unfold resultMemory
        dsimp only
        exact ite_eq_left large
      rw [memoryResult] at mapped ⊢
      rw [mem]
      exact entry.ram address mapped
  · have accepted : count.toNat < 2 ^ 32 := by omega
    have around : setup.pc = s.pc + 12#64 := by simp only [setup, setupView, count, large, ite_true, ite_false]
    obtain ⟨calculated, arithmeticRun, arithView, priorMem, arithSystem⟩ :=
      run_fetched_arithmetic m started setup memory s.pc entry.code entry.profile entry.bare
        layout system around setupRAM
    let cpu := arithmeticResult setup
    have memoryBeforeStore : calculated.mem = m.mem := priorMem.trans held
    have systemBeforeStore := system.trans arithSystem
    have arithRAM : RAMAgrees memory calculated := by
      intro address mapped
      rw [priorMem]
      exact setupRAM address mapped
    have arithPC : cpu.pc = s.pc + 50#64 := by
      change (arithmeticResult setup).pc = _
      rw [arithmetic_pc, around, BitVec.add_assoc]
      try rfl
    have output : outputAddress cpu = outputAddress s := by
      unfold outputAddress
      rw [arithmetic_preserves _ _ (by decide) (by decide), setup_preserves _ _ _ (by decide) (by decide)]
    have size : cpu.reg 6 = count / 6 + count + 56 := by
      change (arithmeticResult setup).reg 6 = _
      rw [arithmetic_result, setup_count, divSixShiftAdd_correct _ accepted]
    obtain ⟨stored, storeRun, storeView, storedRAM, storedMem, storedFootprint, storeSystem⟩ :=
      run_fetched_store m calculated cpu memory s.pc entry.code entry.profile entry.bare
        arithView systemBeforeStore arithRAM arithPC (entry.output calculated cpu systemBeforeStore output)
    let written := memory.write64 (outputAddress cpu) (cpu.reg 6)
    have codeAfter : CallCode m written s.pc := by
      apply entry.code.after_store
      rw [output]
      exact entry.outputSeparate
    have storePC : (cpu.advance 4).pc = s.pc + 54#64 := by
      change cpu.pc + 4#64 = _
      rw [arithPC, BitVec.add_assoc]
      try rfl
    obtain ⟨final, tail, resultView, finalMem, tailSystem⟩ :=
      run_fetched_success m stored (cpu.advance 4) written s.pc codeAfter entry.profile entry.bare
        storeView (systemBeforeStore.trans storeSystem) storedRAM storePC
    have status : readGpr final 10 = some 0 := by
      rw [resultView.gprs, returnCPU_value]
      try rfl
    have arithRA : cpu.reg 1 = setup.reg 1 := arithmetic_preserves setup 1 (by decide) (by decide)
    have returns : final.regs.get? .PC = some (s.reg 1) := by
      calc
        final.regs.get? .PC = some (returnCPU (cpu.advance 4) 0).pc := resultView.pc
        _ = some (s.reg 1) := by
          rw [returnCPU_target, advance_reg, arithRA, setupRA]
          exact congrArg some retAddress
    have architecture : FetchedRun s.pc m (imagePrefix ++ imageArithmetic ++ imageStore ++ imageSuccess) final :=
      ((prefixRun.append arithmeticRun).append storeRun).append tail
    refine ⟨final, ?_, ?_, returns, ?_, ?_,
      systemBeforeStore.trans (storeSystem.trans tailSystem), _, resultView, ?_⟩
    · simpa only [linkedSites, count, large, List.append_assoc, ite_true, ite_false] using architecture
    · unfold ReferenceResult
      rw [reference_machine_size count accepted]
      refine ⟨status, ?_⟩
      have exactSize : BitVec.ofNat 64 (count / 6 + count + 56).toNat = cpu.reg 6 := by
        rw [size, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [exactSize, ← output]
      unfold resizedMemory
      exact finalMem.trans (storedMem.trans
        (putByteList_same_memory _ _ _ memoryBeforeStore))
    · intro r t0 t1 a0 a2
      have arithRetained : cpu.reg r = setup.reg r := arithmetic_preserves setup r t0 t1
      calc
        readGpr final r = some ((returnCPU (cpu.advance 4) 0).reg r) := resultView.gprs r
        _ = some (s.reg r) := by
          rw [returnCPU_keeps _ _ _ a0, advance_reg, arithRetained, setup_preserves memory s r t0 a2]
    · intro address outside
      rw [finalMem]
      have before := storedFootprint address (by simpa [output] using outside)
      rw [before, memoryBeforeStore]
    · intro address mapped
      rw [finalMem]
      have memoryResult : resultMemory memory s = written := by
        unfold resultMemory written
        dsimp only
        change (if 2 ^ 32 ≤ count.toNat then memory else _) = _
        rw [ite_eq_right large, output, size]
      rw [memoryResult] at mapped ⊢
      exact storedRAM address mapped

/-- The original sizing endpoint, projected from the endpoint with modeled RAM. -/
theorem run_fetched_call (m : RegisterMachine) (s : CPU) (memory : Memory)
    (entry : SizingEntry m s memory) :
    ∃ final, FetchedRun s.pc m (linkedSites memory s) final ∧ ReferenceResult m s memory final ∧
      final.regs.get? .PC = some (s.reg 1) ∧ PreservedRegisters s final ∧
      MemoryFootprint m final (outputAddress s) ∧ SystemRegistersAgree m final := by
  obtain ⟨final, path, ref, pc, preserved, footprint, system, _⟩ :=
    run_fetched_call_with_view m s memory entry
  exact ⟨final, path, ref, pc, preserved, footprint, system⟩

end Snappy.CompressSize.RISCV64
