import SnappyProofs.FrameUncompress.RISCV64Cursor
import SnappyProofs.GetUncompressedLength.RISCV64Transfers

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)

set_option maxRecDepth 40000 in
private theorem evenSite {site : Site} (member : site ∈ sites) : site.offset % 2 = 0 := by
  have all : ∀ i : Fin sites.length, sites[i.val].offset % 2 = 0 := by decide +kernel
  obtain ⟨i, valid, equal⟩ := List.getElem_of_mem member
  exact equal ▸ all ⟨i, valid⟩

theorem advanceRegister {start : Invocation} (entry : Entry start) (cursor : Cursor start) {site : Site} {cpu : CPU}
    (known : siteAt site.offset = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.offset)
    (step : RegisterRetires cursor.machine site.encoding.bytes.length site.instruction cpu) :
    ∃ after : Cursor start, Retires start.place.code (wrapperObserved cursor.cpu site) cursor.machine after.machine ∧
      after.cpu = cpu ∧ after.memory = cursor.memory := by
  obtain ⟨_, actual, regs, memory, system⟩ := step
  have aligned := offsetEven entry (evenSite (List.mem_of_find?_eq_some known))
  rw [← pc] at aligned
  have retired := cursor.retire entry known pc aligned actual
  exact ⟨cursor.readOnly regs system memory, retired, rfl, rfl⟩

theorem loadWordAt {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {site : Site} (known : siteAt site.offset = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.offset)
    (base dst : Reg) (imm : BitVec 12)
    (encoding : site.encoding.bytes.length = 4 ∧ site.instruction = .LOAD (imm, .Regidx base, .Regidx dst, false, 8))
    (owns : Within (start.place.borrowed ++ start.place.mutable) (cursor.cpu.reg base + imm.signExtend 64) 8)
    (align : (cursor.cpu.reg base + imm.signExtend 64).toNat % 8 = 0) :
    ∃ after : Cursor start, Retires start.place.code (wrapperObserved cursor.cpu site) cursor.machine after.machine ∧
      after.cpu = (cursor.cpu.put dst (cursor.memory.read64 (cursor.cpu.reg base + imm.signExtend 64))).advance 4 ∧
      after.memory = cursor.memory := by
  apply advanceRegister entry cursor known pc
  rw [encoding.1, encoding.2]
  let seed := setNextPC cursor.machine (cursor.cpu.advance 4).pc
  have stable := cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine (cursor.cpu.advance 4).pc)
  have grant := entry.grants.read seed cursor.memory (cursor.cpu.reg base + imm.signExtend 64) 8 stable
    cursor.grantsStable owns (.inr (.inr ⟨rfl, align⟩))
  apply retire_register_write _ _ cursor.registers
  exact execute_LOAD_RAM seed cursor.cpu cursor.memory base dst imm .double grant.bare
    (cursor.registers.next (cursor.cpu.advance 4).pc) cursor.ram grant.data grant.physical grant.ordinary grant.accessible

theorem loadByteAt {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {site : Site} (known : siteAt site.offset = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.offset)
    (base dst : Reg) (imm : BitVec 12)
    (encoding : site.encoding.bytes.length = 4 ∧ site.instruction = .LOAD (imm, .Regidx base, .Regidx dst, true, 1))
    (owns : Within (start.place.borrowed ++ start.place.mutable) (cursor.cpu.reg base + imm.signExtend 64) 1) :
    ∃ after : Cursor start, Retires start.place.code (wrapperObserved cursor.cpu site) cursor.machine after.machine ∧
      after.cpu = (cursor.cpu.put dst ((cursor.memory.read8 (cursor.cpu.reg base + imm.signExtend 64)).zeroExtend 64)).advance 4 ∧
      after.memory = cursor.memory := by
  apply advanceRegister entry cursor known pc
  rw [encoding.1, encoding.2]
  let seed := setNextPC cursor.machine (cursor.cpu.advance 4).pc
  have stable := cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine (cursor.cpu.advance 4).pc)
  have grant := entry.grants.read seed cursor.memory (cursor.cpu.reg base + imm.signExtend 64) 1 stable
    cursor.grantsStable owns (.inl rfl)
  apply retire_register_write _ _ cursor.registers
  exact execute_LOAD_RAM seed cursor.cpu cursor.memory base dst imm .byte grant.bare
    (cursor.registers.next (cursor.cpu.advance 4).pc) cursor.ram grant.data grant.physical grant.ordinary grant.accessible

end Snappy.FrameUncompress.RISCV64
