import SnappyProofs.CompressSize.RISCV64Setup

noncomputable section

namespace Snappy.CompressSize.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

def outputAddress (s : CPU) : Addr := s.reg 11

structure SizeStoreGrant (m : RegisterMachine) (s : CPU) (memory : Memory) : Prop where
  bare : BareMachine (setNextPC m (s.advance 4).pc)
  ordinaryData : ScalarDataRAM (setNextPC m (s.advance 4).pc) (outputAddress s) 8
  physical : PhysicalRAM (setNextPC m (s.advance 4).pc) (outputAddress s) 8 (.Store .Data)
  outsideDevice : (within_mmio_writable (.Physaddr (outputAddress s)) 8).run
    (setNextPC m (s.advance 4).pc) = .ok false (setNextPC m (s.advance 4).pc)
  writable : memory.canWrite (outputAddress s) 8 = true

private def storedMachine (m : RegisterMachine) (s : CPU) : RegisterMachine :=
  let pc := (s.advance 4).pc
  let seeded := setNextPC m pc
  let stored := putByteList seeded (storeBytes (n := 8) (outputAddress s) (s.reg 6))
  setPC stored pc

/-- The size store retires and writes exactly the physical output word. -/
theorem retire_size_store (m : RegisterMachine) (s : CPU) (memory : Memory)
    (view : RegistersAgree m s) (ram : RAMAgrees memory m) (grant : SizeStoreGrant m s memory) :
    let after := storedMachine m s
    (retireScalar 4 (.STORE (0, .Regidx 6, .Regidx 11, 8))).run m = .ok true after ∧
      RegistersAgree after (s.advance 4) ∧
      RAMAgrees (memory.write64 (outputAddress s) (s.reg 6)) after ∧
      (∀ address, (∀ i < 8, address ≠ (outputAddress s).toNat + i) →
        after.mem.get? address = m.mem.get? address) ∧
      SystemRegistersAgree m after := by
  let pc := (s.advance 4).pc
  let seeded := setNextPC m pc
  let stored := putByteList seeded (storeBytes (n := 8) (outputAddress s) (s.reg 6))
  have addr : s.reg 11 + (0 : BitVec 12).signExtend 64 = outputAddress s := by
    simp [outputAddress]
  have action :
      (executeSupported (.STORE (0, .Regidx 6, .Regidx 11, 8))).run seeded =
        .ok (.Retire_Success ()) stored := by
    have writes := execute_STORE_RAM_exact seeded s 11 6 0 .double grant.bare (view.next pc)
    dsimp only at writes
    rw [addr] at writes
    exact writes grant.ordinaryData grant.physical grant.outsideDevice
  have sameRegs : stored.regs = seeded.regs := putByteList_regs _ _
  have target : stored.regs.get? .nextPC = some pc := by
    rw [sameRegs]
    exact lookup_setNextPC m pc
  have storedView : RegistersAgree stored s := by
    have seededView := view.next pc
    refine ⟨by rw [sameRegs]; exact seededView.pc, ?_⟩
    intro r
    simpa only [readGpr, sameRegs] using seededView.gprs r
  have writeRAM : RAMAgrees (memory.write64 (outputAddress s) (s.reg 6)) stored := by
    rw [← writeByteList_store_eight memory (outputAddress s) (s.reg 6)]
    exact storeBytes_agrees memory seeded (outputAddress s) 8 (s.reg 6) ram grant.physical.inRange
  have system : SystemRegistersAgree seeded stored := fun r _ => by rw [sameRegs]
  refine ⟨run_retireScalar m stored s view 4 _ pc action target, storedView.setPC pc, writeRAM, ?_,
    (SystemRegistersAgree.setNextPC m pc).trans
      (system.trans (SystemRegistersAgree.setPC stored pc))⟩
  intro address outside
  change stored.mem.get? address = seeded.mem.get? address
  apply putByteList_lookup_outside
  intro pair member
  rw [storeBytes, List.mem_ofFn] at member
  obtain ⟨offset, rfl⟩ := member
  exact outside offset.val offset.isLt

def returnCPU (s : CPU) (imm : BitVec 6) : CPU :=
  { s.put 10 ((imm.signExtend 12).signExtend 64) with pc := s.reg 1 &&& ~~~(1 : Addr) }

/-- The common tail sets the requested status and returns through x1 without
changing memory or system registers. -/
theorem retire_size_status_and_return (m : RegisterMachine) (s : CPU)
    (view : RegistersAgree m s) (profile : DecodeProfile m) (imm : BitVec 6) :
    ∃ final, (runArithmetic [(2, .C_LI (imm, .Regidx 10)), (2, .C_JR (.Regidx 1))]).run m =
      .ok true final ∧ RegistersAgree final (returnCPU s imm) ∧
      final.mem = m.mem ∧ SystemRegistersAgree m final := by
  obtain ⟨m1, lit, written, mem1, sys1⟩ := retire_C_LI m s view 10 imm
  let cpu := (s.put 10 ((imm.signExtend 12).signExtend 64)).advance 2
  have keepMisa : m1.regs.get? .misa = some 0x800000000014112d :=
    (sys1 .misa (by unfold IsSystemRegister; decide +kernel)).trans profile.misaValue
  have keepPriv : m1.regs.get? .cur_privilege = some .Machine :=
    (sys1 .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans profile.privilege
  have keepSec : m1.regs.get? .mseccfg = some 0 :=
    (sys1 .mseccfg (by unfold IsSystemRegister; decide +kernel)).trans profile.security
  obtain ⟨final, returns, result, mem2, sys2⟩ :=
    retire_C_JR m1 cpu written 1 _ keepMisa (by decide +kernel) keepPriv keepSec
  have viewFinal : RegistersAgree final (returnCPU s imm) := by
    have same : cpu.reg 1 = s.reg 1 := by simp [cpu, CPU.advance, CPU.put, CPU.reg]
    change RegistersAgree final { cpu with pc := cpu.reg 1 &&& ~~~(1 : Addr) } at result
    rw [same] at result
    exact result
  refine ⟨final, ?_, viewFinal, mem2.trans mem1, sys1.trans sys2⟩
  simp only [runArithmetic]
  rw [run_bind_ok _ _ _ _ _ lit]
  change (runArithmetic [(2, .C_JR (.Regidx 1))]).run m1 = _
  simp only [runArithmetic]
  rw [run_bind_ok _ _ _ _ _ returns]
  try rfl

/-- The actual fetched size store writes only its eight output bytes. -/
theorem run_fetched_store (entry m : RegisterMachine) (s : CPU) (memory : Memory) (base : Addr)
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry)
    (view : RegistersAgree m s) (same : SystemRegistersAgree entry m) (ram : RAMAgrees memory m)
    (located : s.pc = base + 50#64) (grant : SizeStoreGrant m s memory) :
    ∃ after, FetchedRun base m imageStore after ∧ RegistersAgree after (s.advance 4) ∧
      RAMAgrees (memory.write64 (outputAddress s) (s.reg 6)) after ∧
      after.mem = (putByteList m (storeBytes (n := 8) (outputAddress s) (s.reg 6))).mem ∧
      (∀ address, (∀ i < 8, address ≠ (outputAddress s).toNat + i) →
        after.mem.get? address = m.mem.get? address) ∧ SystemRegistersAgree m after := by
  let site := sites[17]'(by decide)
  obtain ⟨store, result, written, frame, system⟩ := retire_size_store m s memory view ram grant
  have pc : m.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) :=
    view.pc.trans (congrArg some located)
  have fetched : retireFetched.run m = .ok (some site.instruction) (storedMachine m s) :=
    fetch_step code profile bare same ram (List.getElem_mem (by decide)) pc store
  exact ⟨storedMachine m s, FetchedRun.step pc fetched (FetchedRun.done base _),
    result, written, rfl, frame, system⟩

private theorem run_fetched_tail (entry m : RegisterMachine) (s : CPU) (memory : Memory) (base : Addr)
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry)
    (view : RegistersAgree m s) (same : SystemRegistersAgree entry m) (ram : RAMAgrees memory m)
    (li ret : Site) (imm : BitVec 6) (memberLI : li ∈ sites) (memberRet : ret ∈ sites)
    (located : s.pc = base + BitVec.ofNat 64 li.offset) (relative : ret.offset = li.offset + 2)
    (liBytes : li.encoding.bytes.length = 2) (retBytes : ret.encoding.bytes.length = 2)
    (liAst : li.instruction = .C_LI (imm, .Regidx 10)) (retAst : ret.instruction = .C_JR (.Regidx 1)) :
    ∃ final, FetchedRun base m [li, ret] final ∧ RegistersAgree final (returnCPU s imm) ∧
      final.mem = m.mem ∧ SystemRegistersAgree m final := by
  obtain ⟨m1, lit, written, mem1, sys1⟩ := retire_C_LI m s view 10 imm
  let cpu := (s.put 10 ((imm.signExtend 12).signExtend 64)).advance 2
  have profileNext := profile.after (same.trans sys1)
  obtain ⟨final, returns, result, mem2, sys2⟩ :=
    retire_C_JR m1 cpu written 1 _ profileNext.misaValue (by decide +kernel)
      profileNext.privilege profileNext.security
  have viewFinal : RegistersAgree final (returnCPU s imm) := by
    have keep : cpu.reg 1 = s.reg 1 := by simp [cpu, CPU.advance, CPU.put, CPU.reg]
    change RegistersAgree final { cpu with pc := cpu.reg 1 &&& ~~~(1 : Addr) } at result
    rw [keep] at result
    exact result
  have firstPC : m.regs.get? .PC = some (base + BitVec.ofNat 64 li.offset) :=
    view.pc.trans (congrArg some located)
  have afterLit : cpu.pc = base + BitVec.ofNat 64 ret.offset := by
    change s.pc + 2#64 = _
    rw [relative, located, BitVec.ofNat_add, BitVec.add_assoc]
  have secondPC := written.pc.trans (congrArg some afterLit)
  have nextRAM : RAMAgrees memory m1 := by
    intro address mapped
    rw [mem1]
    exact ram address mapped
  have selectedLI : (retireScalar li.encoding.bytes.length li.instruction).run m = .ok true m1 := by
    rw [liBytes, liAst]
    exact lit
  have selectedRet : (retireScalar ret.encoding.bytes.length ret.instruction).run m1 = .ok true final := by
    rw [retBytes, retAst]
    exact returns
  have fetchLI := fetch_step code profile bare same ram memberLI firstPC selectedLI
  have fetchRet := fetch_step code profile bare (same.trans sys1) nextRAM memberRet secondPC selectedRet
  exact ⟨final, FetchedRun.step firstPC fetchLI (FetchedRun.step secondPC fetchRet (FetchedRun.done base _)),
    viewFinal, mem2.trans mem1, sys1.trans sys2⟩

/-- Fetch and return through the two successful-tail instructions. -/
theorem run_fetched_success (entry m : RegisterMachine) (s : CPU) (memory : Memory) (base : Addr)
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry)
    (view : RegistersAgree m s) (same : SystemRegistersAgree entry m) (ram : RAMAgrees memory m)
    (located : s.pc = base + 54#64) :
    ∃ final, FetchedRun base m imageSuccess final ∧ RegistersAgree final (returnCPU s 0) ∧
      final.mem = m.mem ∧ SystemRegistersAgree m final :=
  run_fetched_tail entry m s memory base code profile bare view same ram
    (sites[18]'(by decide)) (sites[19]'(by decide)) 0
    (List.getElem_mem (by decide)) (List.getElem_mem (by decide)) located
    rfl rfl rfl rfl rfl

/-- Fetch and return through the two refusal-tail instructions. -/
theorem run_fetched_refusal (entry m : RegisterMachine) (s : CPU) (memory : Memory) (base : Addr)
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry)
    (view : RegistersAgree m s) (same : SystemRegistersAgree entry m) (ram : RAMAgrees memory m)
    (located : s.pc = base + 58#64) :
    ∃ final, FetchedRun base m imageRefusal final ∧ RegistersAgree final (returnCPU s 3) ∧
      final.mem = m.mem ∧ SystemRegistersAgree m final :=
  run_fetched_tail entry m s memory base code profile bare view same ram
    (sites[20]'(by decide)) (sites[21]'(by decide)) 3
    (List.getElem_mem (by decide)) (List.getElem_mem (by decide)) located
    rfl rfl rfl rfl rfl

end Snappy.CompressSize.RISCV64
