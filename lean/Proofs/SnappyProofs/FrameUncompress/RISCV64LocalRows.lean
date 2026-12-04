import SnappyProofs.FrameUncompress.RISCV64Rows

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Region Event separatedPoint site)

def localRow (offset : Nat) : Site := (siteAt offset).getD ⟨0, .compressed 0x7119, .C_ADDI16SP (-8)⟩

structure AtRow (offset width : Nat) (ins : instruction) : Prop where
  present : siteAt (localRow offset).offset = some (localRow offset)
  offsetEq : (localRow offset).offset = offset
  widthEq : (localRow offset).encoding.bytes.length = width
  instructionEq : (localRow offset).instruction = ins

theorem registerRow {start : Invocation} (entry : Entry start) (before : Cursor start) {offset width : Nat}
    {ins : instruction} {cpu : CPU} (row : AtRow offset width ins)
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (actual : RegisterRetires before.machine width ins cpu)
    (data : Snappy.GetUncompressedLength.RISCV64.wrapperData before.cpu ins = []) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset width)
      before.machine after.machine ∧ after.cpu = cpu ∧ after.memory = before.memory := by
  have pcAt : before.cpu.pc = start.place.code + BitVec.ofNat 64 (localRow offset).offset := by rwa [row.offsetEq]
  have retired : RegisterRetires before.machine (localRow offset).encoding.bytes.length
      (localRow offset).instruction cpu := by rwa [row.instructionEq, row.widthEq]
  obtain ⟨next, execution, view, unchanged⟩ := advanceRegister entry before row.present pcAt retired
  have publicEvent : wrapperObserved before.cpu (localRow offset) = site start.place.code offset width := by
    simp only [wrapperObserved, row.instructionEq, row.widthEq, pc, data, site]
  exact ⟨next, publicEvent ▸ execution, view, unchanged⟩

theorem wordRow {start : Invocation} (entry : Entry start) (before : Cursor start) {offset : Nat}
    (src dst : Reg) (imm : BitVec 12) (row : AtRow offset 4 (.LOAD (imm, .Regidx src, .Regidx dst, false, 8)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) (address : Addr)
    (addr : before.cpu.reg src + imm.signExtend 64 = address)
    (owns : Within (start.place.borrowed ++ start.place.mutable) address 8) (align : address.toNat % 8 = 0) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 4 [⟨.read, address, 8⟩])
      before.machine after.machine ∧
      after.cpu = (before.cpu.put dst (before.memory.read64 address)).advance 4 ∧ after.memory = before.memory := by
  have pcAt : before.cpu.pc = start.place.code + BitVec.ofNat 64 (localRow offset).offset := by rwa [row.offsetEq]
  obtain ⟨next, retired, view, unchanged⟩ := loadWordAt entry before row.present pcAt src dst imm
    ⟨row.widthEq, row.instructionEq⟩ (addr.symm ▸ owns) (addr.symm ▸ align)
  have publicEvent : wrapperObserved before.cpu (localRow offset) = site start.place.code offset 4 [⟨.read, address, 8⟩] := by
    simp only [wrapperObserved, row.instructionEq, row.widthEq, pc, site]
    change Snappy.ReadLength.RISCV64.instructionFetch _ _ ++ [⟨.read, before.cpu.reg src + imm.signExtend 64, 8⟩] = _
    rw [addr]
  exact ⟨next, publicEvent ▸ retired, addr ▸ view, unchanged⟩

theorem byteRow {start : Invocation} (entry : Entry start) (before : Cursor start) {offset : Nat}
    (src dst : Reg) (imm : BitVec 12) (row : AtRow offset 4 (.LOAD (imm, .Regidx src, .Regidx dst, true, 1)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) (address : Addr)
    (addr : before.cpu.reg src + imm.signExtend 64 = address)
    (owns : Within (start.place.borrowed ++ start.place.mutable) address 1) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 4 [⟨.read, address, 1⟩])
      before.machine after.machine ∧
      after.cpu = (before.cpu.put dst (((before.memory.read8 address).zeroExtend 64))).advance 4 ∧ after.memory = before.memory := by
  have pcAt : before.cpu.pc = start.place.code + BitVec.ofNat 64 (localRow offset).offset := by rwa [row.offsetEq]
  obtain ⟨next, retired, view, unchanged⟩ := loadByteAt entry before row.present pcAt src dst imm
    ⟨row.widthEq, row.instructionEq⟩ (addr.symm ▸ owns)
  have publicEvent : wrapperObserved before.cpu (localRow offset) = site start.place.code offset 4 [⟨.read, address, 1⟩] := by
    simp only [wrapperObserved, row.instructionEq, row.widthEq, pc, site]
    change Snappy.ReadLength.RISCV64.instructionFetch _ _ ++ [⟨.read, before.cpu.reg src + imm.signExtend 64, 1⟩] = _
    rw [addr]
  exact ⟨next, publicEvent ▸ retired, addr ▸ view, unchanged⟩

theorem borrowedReadWord {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {region : Region} (borrowed : region ∈ start.place.borrowed) {address : Addr} (range : region.contains address 8) :
    cursor.memory.read64 address = start.memory.read64 address := by
  have valid := entry.mapped region (List.mem_append_left _ (List.mem_append_right _ borrowed))
  apply read64_eq_of_cells
  intro i small
  apply cursor.cells
  rintro ⟨other, member, inside⟩
  have lane := (Snappy.GetUncompressedLength.RISCV64.containedAt valid range small).2
  exact separatedPoint (entry.writeSeparate other member region (List.mem_append_right _ borrowed)) inside lane

theorem advancedPC {code : Addr} {before after : CPU} {offset width : Nat}
    (pc : before.pc = code + BitVec.ofNat 64 offset) (advance : after.pc = before.pc + BitVec.ofNat 64 width) :
    after.pc = code + BitVec.ofNat 64 (offset + width) := by
  rw [advance, pc, BitVec.add_assoc, BitVec.ofNat_add]

end Snappy.FrameUncompress.RISCV64
