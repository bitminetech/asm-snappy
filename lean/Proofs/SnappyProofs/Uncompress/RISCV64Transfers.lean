import SnappyProofs.Uncompress.RISCV64Prologue
import SnappyProofs.GetUncompressedLength.RISCV64Transfers

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)

open Snappy.GetUncompressedLength.RISCV64 (stackAddress retireStackStore savedStackMachine_frame)

theorem advanceRegister {start : Invocation} (entry : Entry start) (cursor : Cursor start) {site : Site} {v : CPU}
    (located : siteAt site.1 = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (retire : RegisterRetires cursor.machine site.2.1.bytes.length site.2.2 v) (abi : Keeps cursor.cpu v) :
    ∃ after : Cursor start, Step start.place.code (observed cursor.cpu site)
      cursor.machine after.machine ∧ after.cpu = v ∧ after.memory = cursor.memory := by
  obtain ⟨finish, ran, regs, mem, system⟩ := retire
  have retired := cursorRetires entry cursor located pc
    (evenPC entry pc (siteEven (List.mem_of_find?_eq_some located))) ran
  exact ⟨cursor.advance regs system mem abi, retired, rfl, rfl⟩

theorem loadWordAt {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {site : Site} (located : siteAt site.1 = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (base dst : Reg) (imm : BitVec 12)
    (encoding : site.2.1.bytes.length = 4 ∧ site.2.2 = .LOAD (imm, .Regidx base, .Regidx dst, false, 8))
    (owns : Readable start.place (cursor.cpu.reg base + imm.signExtend 64) 8)
    (align : (cursor.cpu.reg base + imm.signExtend 64).toNat % 8 = 0) (scratch : ¬Untouched dst) :
    ∃ after : Cursor start, Step start.place.code (observed cursor.cpu site)
      cursor.machine after.machine ∧ after.cpu =
        (cursor.cpu.put dst (cursor.memory.read64 (cursor.cpu.reg base + imm.signExtend 64))).advance 4 ∧
      after.memory = cursor.memory := by
  refine advanceRegister entry cursor located pc ?_ (keepsWrite cursor.cpu dst _ scratch)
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
    ∃ after : Cursor start, Step start.place.code (observed cursor.cpu site)
      cursor.machine after.machine ∧ after.cpu = cursor.cpu.advance 2 ∧
      after.memory = cursor.memory.write64 (stackAddress cursor.cpu slot) (cursor.cpu.reg src) := by
  let seed := setNextPC cursor.machine (cursor.cpu.advance 2).pc
  have stable := cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine (cursor.cpu.advance 2).pc)
  have grant := entry.grants.write seed cursor.memory (stackAddress cursor.cpu slot) 8 stable cursor.permissions (Or.inl owns) (.inr ⟨rfl, align⟩)
  obtain ⟨ran, regs, ram, system⟩ := retireStackStore cursor.machine cursor.cpu cursor.memory cursor.registers
    cursor.ram slot src grant.bare ⟨grant.data, grant.physical, grant.ordinary⟩
  let after := cursor.write entry (Or.inl owns) regs system ram (savedStackMachine_frame cursor.machine cursor.cpu slot src) (fun _ _ => rfl)
  have transition : (retireScalar site.2.1.bytes.length site.2.2).run cursor.machine = .ok true after.machine := by
    rwa [encoding.1, encoding.2]
  exact ⟨after, cursorRetires entry cursor located pc (evenPC entry pc
    (siteEven (List.mem_of_find?_eq_some located))) transition, rfl, rfl⟩

end Snappy.Uncompress.RISCV64
