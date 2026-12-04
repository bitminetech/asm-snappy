import SnappyProofs.Compress.RISCV64Prologue
import SnappyProofs.GetUncompressedLength.RISCV64Transfers

noncomputable section

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)

open Snappy.GetUncompressedLength.RISCV64 (stackAddress retireStackStore savedStackMachine_frame)

theorem advanceRegister {start : Invocation} {image : Encoder.Image} (entry : Entry image start) (cursor : Cursor start) {site : Site} {v : CPU}
    (located : siteAt site.1 = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (retire : RegisterRetires cursor.machine site.2.1.bytes.length site.2.2 v) :
    ∃ after : Cursor start, Encoder.Retirement wrapperImage start.place.code (observed cursor.cpu site)
      cursor.machine after.machine ∧ after.cpu = v ∧ after.memory = cursor.memory := by
  obtain ⟨finish, ran, regs, mem, system⟩ := retire
  have retired := cursorRetires entry cursor located pc ran
  exact ⟨cursor.advance regs system mem, retired, rfl, rfl⟩

theorem loadWordAt {start : Invocation} {image : Encoder.Image} (entry : Entry image start) (cursor : Cursor start)
    {site : Site} (located : siteAt site.1 = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (base dst : Reg) (imm : BitVec 12)
    (encoding : site.2.1.bytes.length = 4 ∧ site.2.2 = .LOAD (imm, .Regidx base, .Regidx dst, false, 8))
    (owns : Readable start.place (cursor.cpu.reg base + imm.signExtend 64) 8)
    (align : (cursor.cpu.reg base + imm.signExtend 64).toNat % 8 = 0) :
    ∃ after : Cursor start, Encoder.Retirement wrapperImage start.place.code (observed cursor.cpu site)
      cursor.machine after.machine ∧ after.cpu =
        (cursor.cpu.put dst (cursor.memory.read64 (cursor.cpu.reg base + imm.signExtend 64))).advance 4 ∧
      after.memory = cursor.memory := by
  refine advanceRegister entry cursor located pc ?_
  rw [encoding.1, encoding.2]
  let seed := setNextPC cursor.machine (cursor.cpu.advance 4).pc
  have stable := cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine (cursor.cpu.advance 4).pc)
  have grant := entry.grants.read seed cursor.memory (cursor.cpu.reg base + imm.signExtend 64) 8 stable
    cursor.permissions owns (.inr ⟨.inr (.inr rfl), align⟩)
  apply retire_register_write _ _ cursor.registers
  exact execute_LOAD_RAM seed cursor.cpu cursor.memory base dst imm .double grant.bare
    (cursor.registers.next (cursor.cpu.advance 4).pc) cursor.ram grant.data grant.physical grant.ordinary grant.accessible

theorem storeStackAt {start : Invocation} {image : Encoder.Image} (entry : Entry image start) (cursor : Cursor start)
    {site : Site} (located : siteAt site.1 = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (slot : BitVec 6) (src : Reg)
    (encoding : site.2.1.bytes.length = 2 ∧ site.2.2 = .C_SDSP (slot, .Regidx src))
    (owns : start.place.fullStack.contains (stackAddress cursor.cpu slot) 8) (align : (stackAddress cursor.cpu slot).toNat % 8 = 0) :
    ∃ after : Cursor start, Encoder.Retirement wrapperImage start.place.code (observed cursor.cpu site)
      cursor.machine after.machine ∧ after.cpu = cursor.cpu.advance 2 ∧
      after.memory = cursor.memory.write64 (stackAddress cursor.cpu slot) (cursor.cpu.reg src) := by
  let seed := setNextPC cursor.machine (cursor.cpu.advance 2).pc
  have stable := cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine (cursor.cpu.advance 2).pc)
  have grant := entry.grants.write seed cursor.memory (stackAddress cursor.cpu slot) 8 stable cursor.permissions (Or.inl owns) (.inr ⟨.inr (.inr rfl), align⟩)
  obtain ⟨ran, regs, ram, system⟩ := retireStackStore cursor.machine cursor.cpu cursor.memory cursor.registers
    cursor.ram slot src grant.bare ⟨grant.data, grant.physical, grant.ordinary⟩
  let after := cursor.write64 (Cursor.stackByte entry owns) regs system ram (savedStackMachine_frame cursor.machine cursor.cpu slot src)
  have transition : (retireScalar site.2.1.bytes.length site.2.2).run cursor.machine = .ok true after.machine := by
    rwa [encoding.1, encoding.2]
  exact ⟨after, cursorRetires entry cursor located pc transition, rfl, rfl⟩

theorem registerAt {start : Invocation} {image : Encoder.Image} (entry : Entry image start) (cur : Cursor start)
    {offset width : Nat} {site : Site} {instruction : instruction} {v : CPU}
    (located : siteAt site.1 = some site) (index : site.1 = offset)
    (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (encoded : site.2.1.bytes.length = width) (decoded : site.2.2 = instruction)
    (pureOp : Encoder.data cur.cpu instruction = [])
    (semantics : RegisterRetires cur.machine width instruction v) :
    ∃ after : Cursor start, Encoder.Retirement wrapperImage start.place.code
      (Snappy.ReadLength.RISCV64.site start.place.code offset width) cur.machine after.machine ∧
      after.cpu = v ∧ after.memory = cur.memory := by
  have atInstruction : cur.cpu.pc = start.place.code + BitVec.ofNat 64 site.1 := by rwa [index]
  have ran : RegisterRetires cur.machine site.2.1.bytes.length site.2.2 v := by
    rwa [encoded, decoded]
  obtain ⟨after, step, cpu, mem⟩ := advanceRegister entry cur located atInstruction ran
  have event : observed cur.cpu site = Snappy.ReadLength.RISCV64.site start.place.code offset width := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc, encoded, decoded, pureOp]
  exact ⟨after, event ▸ step, cpu, mem⟩

end Snappy.Compress.RISCV64
