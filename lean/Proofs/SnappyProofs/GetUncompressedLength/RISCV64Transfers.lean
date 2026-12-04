import SnappyProofs.GetUncompressedLength.RISCV64Prologue

noncomputable section

namespace Snappy.GetUncompressedLength.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)

theorem siteEven : ∀ site ∈ sites, site.1 % 2 = 0 := by decide +kernel

theorem advanceRegister {start : Invocation} (entry : Entry start) (cursor : Cursor start) {site : Site} {v : CPU}
    (located : siteAt site.1 = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (retire : RegisterRetires cursor.machine site.2.1.bytes.length site.2.2 v) :
    ∃ after : Cursor start, Step start.place.code start.place.readerBase (observed cursor.cpu site)
      cursor.machine after.machine ∧ after.cpu = v ∧ after.memory = cursor.memory := by
  obtain ⟨finish, ran, regs, mem, system⟩ := retire
  have retired := cursorRetires entry cursor located pc
    (evenPC entry pc (siteEven site (List.mem_of_find?_eq_some located))) ran
  exact ⟨cursor.advance regs system mem, retired, rfl, rfl⟩

theorem retireMove (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s) (dst src : Reg) :
    RegisterRetires m 2 (.C_MV (.Regidx dst, .Regidx src)) ((s.put dst (s.reg src)).advance 2) := by
  apply retire_expanded_register_write m s view 2 _ (.RTYPE (.Regidx src, .Regidx 0, .Regidx dst, .ADD))
  · rfl
  · have result := run_RTYPE _ s (view.next (s.advance 2).pc) dst 0 src .ADD
    dsimp only at result
    have zero : (0 : Addr) = 0#64 := rfl
    change (execute_RTYPE (.Regidx src) (.Regidx 0) (.Regidx dst) .ADD).run (setNextPC m (s.advance 2).pc) = _
    simpa only [reg_zero, zero, BitVec.zero_add] using result

theorem retireAdd (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s) (dst src : Reg) :
    RegisterRetires m 2 (.C_ADD (.Regidx dst, .Regidx src)) ((s.put dst (s.reg dst + s.reg src)).advance 2) := by
  apply retire_expanded_register_write m s view 2 _ (.RTYPE (.Regidx src, .Regidx dst, .Regidx dst, .ADD))
  · rfl
  · exact run_RTYPE _ s (view.next (s.advance 2).pc) dst dst src .ADD

def stackArgImmediate (offset : BitVec 8) : BitVec 12 := 0#2 ++ (offset ++ 0#2)

theorem retireStackArgument (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s)
    (compressed : BitVec 3) (dest : Reg) (offset : BitVec 8)
    (register : creg2reg_idx (.Cregidx compressed) = .Regidx dest) :
    let imm := stackArgImmediate offset
    RegisterRetires m 2 (.C_ADDI4SPN (.Cregidx compressed, offset))
      ((s.put dest (s.reg 2 + imm.signExtend 64)).advance 2) := by
  dsimp only
  apply retire_expanded_register_write m s view 2 _ (.ITYPE (stackArgImmediate offset, .Regidx 2, .Regidx dest, .ADDI))
  · change (pure (execute_C_ADDI4SPN (.Cregidx compressed) offset) : SailM ExecutionResult).run _ = _
    unfold execute_C_ADDI4SPN
    rw [register]
    rfl
  · exact run_ITYPE _ s (view.next (s.advance 2).pc) dest 2 (stackArgImmediate offset) .ADDI

theorem loadWordAt {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {site : Site} (located : siteAt site.1 = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (base dst : Reg) (imm : BitVec 12)
    (encoding : site.2.1.bytes.length = 4 ∧ site.2.2 = .LOAD (imm, .Regidx base, .Regidx dst, false, 8))
    (owns : PermittedRead start.place (cursor.cpu.reg base + imm.signExtend 64) 8)
    (align : (cursor.cpu.reg base + imm.signExtend 64).toNat % 8 = 0) :
    ∃ after : Cursor start, Step start.place.code start.place.readerBase (observed cursor.cpu site)
      cursor.machine after.machine ∧ after.cpu =
        (cursor.cpu.put dst (cursor.memory.read64 (cursor.cpu.reg base + imm.signExtend 64))).advance 4 ∧
      after.memory = cursor.memory := by
  apply advanceRegister entry cursor located pc
  rw [encoding.1, encoding.2]
  let seed := setNextPC cursor.machine (cursor.cpu.advance 4).pc
  have stable := cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine (cursor.cpu.advance 4).pc)
  have grant := entry.grants.read seed cursor.memory (cursor.cpu.reg base + imm.signExtend 64) 8 stable
    cursor.permissions owns (Or.inr ⟨rfl, align⟩)
  apply retire_register_write _ _ cursor.registers
  exact execute_LOAD_RAM seed cursor.cpu cursor.memory base dst imm .double grant.bare
    (cursor.registers.next (cursor.cpu.advance 4).pc) cursor.ram grant.data grant.physical grant.ordinary grant.accessible

theorem storeStackAt {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {site : Site} (located : siteAt site.1 = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (slot : BitVec 6) (src : Reg)
    (encoding : site.2.1.bytes.length = 2 ∧ site.2.2 = .C_SDSP (slot, .Regidx src))
    (owns : start.place.stack.contains (stackAddress cursor.cpu slot) 8) (align : (stackAddress cursor.cpu slot).toNat % 8 = 0) :
    ∃ after : Cursor start, Step start.place.code start.place.readerBase (observed cursor.cpu site)
      cursor.machine after.machine ∧ after.cpu = cursor.cpu.advance 2 ∧
      after.memory = cursor.memory.write64 (stackAddress cursor.cpu slot) (cursor.cpu.reg src) := by
  let seed := setNextPC cursor.machine (cursor.cpu.advance 2).pc
  have stable := cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine (cursor.cpu.advance 2).pc)
  have grant := entry.grants.write seed cursor.memory (stackAddress cursor.cpu slot) stable cursor.permissions (Or.inl owns) align
  obtain ⟨ran, regs, ram, system⟩ := retireStackStore cursor.machine cursor.cpu cursor.memory cursor.registers
    cursor.ram slot src grant.bare ⟨grant.data, grant.physical, grant.ordinary⟩
  let after := cursor.write entry (Or.inl owns) regs system ram (savedStackMachine_frame cursor.machine cursor.cpu slot src)
  have transition : (retireScalar site.2.1.bytes.length site.2.2).run cursor.machine = .ok true after.machine := by
    rwa [encoding.1, encoding.2]
  exact ⟨after, cursorRetires entry cursor located pc (evenPC entry pc
    (siteEven site (List.mem_of_find?_eq_some located))) transition, rfl, rfl⟩

end Snappy.GetUncompressedLength.RISCV64
