import SnappyProofs.CompressBlock.RISCV64Cursor
import SnappyProofs.CompressBlock.RISCV64Half
import SnappyProofs.GetUncompressedLength.RISCV64Transfers

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Encoding Site)
open Snappy.Compress.RISCV64.Encoder

theorem Cursor.regStep {start : Call} (c : Cursor start) (entry : Entry image start) {site : Site} {v : CPU}
    (located : siteAt site.offset = some site) (pc : c.cpu.pc = start.code + BitVec.ofNat 64 site.offset)
    (retire : RegisterRetires c.machine site.encoding.bytes.length site.instruction v)
    (scope : DataScoped start c.cpu site := by apply scopeDataEmpty; rfl) :
    ∃ after : Cursor start, Retirement image start.code (observed c.cpu site) c.machine after.machine ∧
      after.cpu = v ∧ after.memory = c.memory := by
  obtain ⟨final, ran, regs, mem, system⟩ := retire
  have retired := c.retire entry located pc ran
  have history := c.history.extend retired (c.observedScope entry located pc scope)
  exact ⟨c.advance regs system mem history, retired, rfl, rfl⟩

theorem Cursor.load64 {start : Call} (c : Cursor start) (entry : Entry image start) {site : Site}
    (located : siteAt site.offset = some site) (pc : c.cpu.pc = start.code + BitVec.ofNat 64 site.offset)
    (base dst : Reg) (imm : BitVec 12)
    (encoding : site.encoding.bytes.length = 4 ∧ site.instruction = .LOAD (imm, .Regidx base, .Regidx dst, false, 8))
    (owns : Readable start (c.cpu.reg base + imm.signExtend 64) 8)
    (align : (c.cpu.reg base + imm.signExtend 64).toNat % 8 = 0) :
    ∃ after : Cursor start, Retirement image start.code (observed c.cpu site) c.machine after.machine ∧
      after.cpu = (c.cpu.put dst (c.memory.read64 (c.cpu.reg base + imm.signExtend 64))).advance 4 ∧
      after.memory = c.memory := by
  apply c.regStep entry located pc (scope := scopeDataRead (by rw [encoding.2]; rfl) owns)
  rw [encoding.1, encoding.2]
  let seed := setNextPC c.machine (c.cpu.advance 4).pc
  have stable := c.system.trans (SystemRegistersAgree.setNextPC c.machine (c.cpu.advance 4).pc)
  have grant := entry.grants.read seed c.memory (c.cpu.reg base + imm.signExtend 64) 8 stable
    c.permissions owns (.inr ⟨.inr (.inr rfl), align⟩)
  apply retire_register_write _ _ c.registers
  exact execute_LOAD_RAM seed c.cpu c.memory base dst imm .double grant.bare
    (c.registers.next (c.cpu.advance 4).pc) c.ram grant.data grant.physical grant.ordinary grant.accessible

theorem Cursor.load8 {start : Call} (c : Cursor start) (entry : Entry image start) {site : Site}
    (located : siteAt site.offset = some site) (pc : c.cpu.pc = start.code + BitVec.ofNat 64 site.offset)
    (base dst : Reg) (imm : BitVec 12)
    (encoding : site.encoding.bytes.length = 4 ∧ site.instruction = .LOAD (imm, .Regidx base, .Regidx dst, true, 1))
    (owns : Readable start (c.cpu.reg base + imm.signExtend 64) 1) :
    ∃ after : Cursor start, Retirement image start.code (observed c.cpu site) c.machine after.machine ∧
      after.cpu = (c.cpu.put dst ((c.memory.read8 (c.cpu.reg base + imm.signExtend 64)).zeroExtend 64)).advance 4 ∧
      after.memory = c.memory := by
  apply c.regStep entry located pc (scope := scopeDataRead (by rw [encoding.2]; rfl) owns)
  rw [encoding.1, encoding.2]
  let seed := setNextPC c.machine (c.cpu.advance 4).pc
  have stable := c.system.trans (SystemRegistersAgree.setNextPC c.machine (c.cpu.advance 4).pc)
  have grant := entry.grants.read seed c.memory (c.cpu.reg base + imm.signExtend 64) 1 stable
    c.permissions owns (.inl rfl)
  apply retire_register_write _ _ c.registers
  exact execute_LOAD_RAM seed c.cpu c.memory base dst imm .byte grant.bare
    (c.registers.next (c.cpu.advance 4).pc) c.ram grant.data grant.physical grant.ordinary grant.accessible

theorem Cursor.load16 {start : Call} (c : Cursor start) (entry : Entry image start) {site : Site}
    (located : siteAt site.offset = some site) (pc : c.cpu.pc = start.code + BitVec.ofNat 64 site.offset)
    (base dst : Reg) (imm : BitVec 12)
    (encoding : site.encoding.bytes.length = 4 ∧ site.instruction = .LOAD (imm, .Regidx base, .Regidx dst, true, 2))
    (owns : Readable start (c.cpu.reg base + imm.signExtend 64) 2)
    (align : (c.cpu.reg base + imm.signExtend 64).toNat % 2 = 0) :
    ∃ after : Cursor start, Retirement image start.code (observed c.cpu site) c.machine after.machine ∧
      after.cpu = (c.cpu.put dst ((c.memory.read16 (c.cpu.reg base + imm.signExtend 64)).zeroExtend 64)).advance 4 ∧
      after.memory = c.memory := by
  apply c.regStep entry located pc (scope := scopeDataRead (by rw [encoding.2]; rfl) owns)
  rw [encoding.1, encoding.2]
  let seed := setNextPC c.machine (c.cpu.advance 4).pc
  have stable := c.system.trans (SystemRegistersAgree.setNextPC c.machine (c.cpu.advance 4).pc)
  have grant := entry.grants.read seed c.memory (c.cpu.reg base + imm.signExtend 64) 2 stable
    c.permissions owns (.inr ⟨.inl rfl, align⟩)
  apply retire_register_write _ _ c.registers
  exact execute_LHU seed c.cpu c.memory base dst imm grant.bare
    (c.registers.next (c.cpu.advance 4).pc) c.ram grant.data grant.physical grant.ordinary grant.accessible

theorem Cursor.loadSpanPointer {start : Call} (c : Cursor start) (entry : Entry image start)
    (pc : c.cpu.pc = start.code + 24#64) (owns : Readable start (c.cpu.reg 10) 8)
    (align : (c.cpu.reg 10).toNat % 8 = 0) :
    let site : Site := ⟨24, .compressed 0x6104, .C_LD (0, .Cregidx 2, .Cregidx 1)⟩
    ∃ after : Cursor start, Retirement image start.code (observed c.cpu site) c.machine after.machine ∧
      after.cpu = (c.cpu.put 9 (c.memory.read64 (c.cpu.reg 10))).advance 2 ∧
      after.memory = c.memory := by
  intro site
  have scope : DataScoped start c.cpu site := by
    apply scopeDataRead _ owns
    change ([⟨.read, c.cpu.reg 10 + 0#64, 8⟩] : Snappy.ReadLength.RISCV64.Event) = _
    rw [BitVec.add_zero]
  apply c.regStep entry (site := site) rfl pc (scope := scope)
  let seed := setNextPC c.machine (c.cpu.advance 2).pc
  have stable := c.system.trans (SystemRegistersAgree.setNextPC c.machine (c.cpu.advance 2).pc)
  have grant := entry.grants.read seed c.memory (c.cpu.reg 10) 8 stable c.permissions owns
    (.inr ⟨.inr (.inr rfl), align⟩)
  apply retire_expanded_register_write _ _ c.registers 2 _
    (.LOAD (0, .Regidx 10, .Regidx 9, false, 8)) 9 (c.memory.read64 (c.cpu.reg 10))
  · rfl
  · have loaded := execute_LOAD_RAM seed c.cpu c.memory 10 9 0 .double grant.bare
        (c.registers.next (c.cpu.advance 2).pc) c.ram
    rw [show c.cpu.reg 10 + (0 : BitVec 12).signExtend 64 = c.cpu.reg 10 by simp] at loaded
    exact loaded grant.data grant.physical grant.ordinary grant.accessible

end Snappy.CompressBlock.RISCV64
