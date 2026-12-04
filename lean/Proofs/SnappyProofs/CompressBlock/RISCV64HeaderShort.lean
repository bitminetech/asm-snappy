import SnappyProofs.CompressBlock.RISCV64CopyBytes

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event pcEven_offset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 14000000

def LiteralLoop.header (loop : LiteralLoop) : Nat := loop.offset - 78

private def subtractLength (loop : LiteralLoop) : Site :=
  ⟨loop.header, .base 0x418c82b3, .RTYPE (.Regidx 24, .Regidx 25, .Regidx 5, .SUB)⟩
private def minusOne (loop : LiteralLoop) : Site :=
  ⟨loop.header + 4, .compressed 0x12fd, .C_ADDI (-1, .Regidx 5)⟩
private def setThreshold (loop : LiteralLoop) : Site :=
  ⟨loop.header + 6, .base 0x03c00313, .ITYPE (60, .Regidx 0, .Regidx 6, .ADDI)⟩
private def testLength (loop : LiteralLoop) : Site :=
  ⟨loop.header + 10, .base 0x0062f863, .BTYPE (16, .Regidx 6, .Regidx 5, .BGEU)⟩
private def calculateTag (loop : LiteralLoop) : Site :=
  ⟨loop.header + 14, .base 0x00229313, .SHIFTIOP (2, .Regidx 5, .Regidx 6, .SLLI)⟩
private def storeTag (loop : LiteralLoop) : Site :=
  ⟨loop.header + 18, .base 0x006a8023, .STORE (0, .Regidx 6, .Regidx 21, 1)⟩
private def advanceOutput (loop : LiteralLoop) : Site :=
  ⟨loop.header + 22, .compressed 0x0a85, .C_ADDI (1, .Regidx 21)⟩
private def jumpPayload (loop : LiteralLoop) : Site :=
  ⟨loop.header + 24, .compressed 0xa805, .C_J 24⟩
private def plusOne (loop : LiteralLoop) : Site :=
  ⟨loop.header + 72, .compressed 0x0285, .C_ADDI (1, .Regidx 5)⟩
private def inputAddress (loop : LiteralLoop) : Site :=
  ⟨loop.header + 74, .base 0x01848333, .RTYPE (.Regidx 24, .Regidx 9, .Regidx 6, .ADD)⟩

private theorem shortRows (loop : LiteralLoop) :
    siteAt (subtractLength loop).offset = some (subtractLength loop) ∧
    siteAt (minusOne loop).offset = some (minusOne loop) ∧
    siteAt (setThreshold loop).offset = some (setThreshold loop) ∧
    siteAt (testLength loop).offset = some (testLength loop) ∧
    siteAt (calculateTag loop).offset = some (calculateTag loop) ∧
    siteAt (storeTag loop).offset = some (storeTag loop) ∧
    siteAt (advanceOutput loop).offset = some (advanceOutput loop) ∧
    siteAt (jumpPayload loop).offset = some (jumpPayload loop) ∧
    siteAt (plusOne loop).offset = some (plusOne loop) ∧
    siteAt (inputAddress loop).offset = some (inputAddress loop) := by
  cases loop <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) :
    (s.advance n).reg r = s.reg r := rfl

@[simp] private theorem reg_changePC (s : CPU) (a : Addr) (r : Reg) :
    ({s with pc := a} : CPU).reg r = s.reg r := rfl

private theorem afterPC (base : Addr) (offset width : Nat) :
    (base + BitVec.ofNat 64 offset) + BitVec.ofNat 64 width =
      base + BitVec.ofNat 64 (offset + width) := by rw [BitVec.add_assoc, BitVec.ofNat_add]

def shortTag (n : Nat) : BitVec 8 := BitVec.ofNat 8 (4 * (n - 1))

def shortHeaderTrace (code : Addr) (loop : LiteralLoop) (dest : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site code loop.header 4,
   Snappy.ReadLength.RISCV64.site code (loop.header + 4) 2,
   Snappy.ReadLength.RISCV64.site code (loop.header + 6) 4,
   Snappy.ReadLength.RISCV64.site code (loop.header + 10) 4,
   Snappy.ReadLength.RISCV64.site code (loop.header + 14) 4,
   Snappy.ReadLength.RISCV64.site code (loop.header + 18) 4 [⟨.write, dest, 1⟩],
   Snappy.ReadLength.RISCV64.site code (loop.header + 22) 2,
   Snappy.ReadLength.RISCV64.site code (loop.header + 24) 2,
   Snappy.ReadLength.RISCV64.site code (loop.header + 72) 2,
   Snappy.ReadLength.RISCV64.site code (loop.header + 74) 4]

theorem ownsShortHeader (start : Call) (loop : LiteralLoop) (dest : Addr) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (shortHeaderTrace start.code loop dest) := by
  apply OwnsEvents.noWritesNeeded
  intro event listed op seen read lane fits
  simp only [shortHeaderTrace, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have found := read_in_data seen read
    simp only [List.mem_singleton, List.not_mem_nil] at found
  subst op
  cases read

structure ShortHeader (start : Call) (before after : Cursor start) (loop : LiteralLoop)
    (length : Nat) (events : List Event) : Prop where
  retired : Path image start.code events before.machine after.machine
  steps : events.length = 10
  pc : after.cpu.pc = start.code + BitVec.ofNat 64 loop.offset
  remaining : after.cpu.reg 5 = BitVec.ofNat 64 length
  source : after.cpu.reg 6 = before.cpu.reg 9 + before.cpu.reg 24
  dest : after.cpu.reg 21 = before.cpu.reg 21 + 1#64
  keeps : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 21 → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory.write8 (before.cpu.reg 21) (shortTag length)
  exactTrace : events = shortHeaderTrace start.code loop (before.cpu.reg 21)

/-- Executes the single-byte literal tag and positions the live registers
at the common copy loop. The three inline occurrences share this proof. -/
theorem emitShortHeader {start : Call} (entry : Entry image start) (a : Cursor start) (loop : LiteralLoop)
    (length : Nat) (positive : 0 < length) (small : length ≤ 60)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 loop.header)
    (interval : a.cpu.reg 25 - a.cpu.reg 24 = BitVec.ofNat 64 length)
    (write : Writable start (a.cpu.reg 21) 1) :
    ∃ after : Cursor start, ∃ events, ShortHeader start a after loop length events := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := shortRows loop
  have subtract : RegisterRetires a.machine 4 (subtractLength loop).instruction
      ((a.cpu.put 5 (a.cpu.reg 25 - a.cpu.reg 24)).advance 4) := by
    apply retire_register_write _ _ a.registers
    exact run_RTYPE _ _ (a.registers.next (a.cpu.advance 4).pc) 5 25 24 .SUB
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry s0 pc subtract
  have bPC : b.cpu.pc = start.code + BitVec.ofNat 64 (minusOne loop).offset := by
    rw [bCPU, CPU.advance, pc_put, pc, afterPC]
    rfl
  obtain ⟨c, p1, cCPU, cMem⟩ := b.regStep entry s1 bPC (retire_C_ADDI_exact _ _ b.registers 5 (-1))
  have cPC : c.cpu.pc = start.code + BitVec.ofNat 64 (setThreshold loop).offset := by
    rw [cCPU, CPU.advance, pc_put, bPC, afterPC]
    rfl
  have threshold : RegisterRetires c.machine 4 (setThreshold loop).instruction ((c.cpu.put 6 60#64).advance 4) := by
    apply retire_register_write _ _ c.registers
    have actual := run_ITYPE (setNextPC c.machine (c.cpu.advance 4).pc)
      c.cpu (c.registers.next (c.cpu.advance 4).pc) 6 0 60 .ADDI
    dsimp only at actual
    rw [reg_zero, show (0 : Addr) + (60 : BitVec 12).signExtend 64 = 60#64 by decide +kernel] at actual
    exact actual
  obtain ⟨d, p2, dCPU, dMem⟩ := c.regStep entry s2 cPC threshold
  have dPC : d.cpu.pc = start.code + BitVec.ofNat 64 (testLength loop).offset := by
    rw [dCPU, CPU.advance, pc_put, cPC, afterPC]
    rfl
  have dCount : d.cpu.reg 5 = BitVec.ofNat 64 (length - 1) := by
    have raw : d.cpu.reg 5 = (a.cpu.reg 25 - a.cpu.reg 24) + (-1#64) := by
      simp [dCPU, cCPU, bCPU, reg_put]
    rw [raw, interval]
    have lengthEq : BitVec.ofNat 64 length = BitVec.ofNat 64 (length - 1) + 1#64 := by
      change _ = BitVec.ofNat 64 (length - 1) + BitVec.ofNat 64 1
      rw [BitVec.ofNat_add_ofNat, Nat.sub_add_cancel (by omega)]
    rw [lengthEq]
    bv_omega
  have dThreshold : d.cpu.reg 6 = 60#64 := by simp [dCPU, reg_put]
  have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
  have branchAligned : Sail.BitVec.access (d.cpu.pc + (16 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [dPC, BitVec.add_assoc]
    apply pcEven_offset even
    cases loop <;> decide
  obtain ⟨e, p3, eCPU, eMem⟩ := d.branch entry s3 dPC 5 6 16 .BGEU ⟨rfl, rfl⟩ branchAligned
  have branchOff : branchTaken .BGEU (d.cpu.reg 5) (d.cpu.reg 6) = false := by
    rw [dCount, dThreshold]
    simp only [branchTaken, BitVec.toNat_ofNat]
    have fits : length - 1 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt fits]
    exact decide_eq_false (by omega)
  rw [branchOff] at eCPU
  simp only [Bool.false_eq_true, ↓reduceIte] at eCPU
  have ePC : e.cpu.pc = start.code + BitVec.ofNat 64 (calculateTag loop).offset := by
    rw [eCPU, CPU.advance, dPC, afterPC]
    rfl
  have eRegs (r : Reg) : e.cpu.reg r = d.cpu.reg r := by rw [eCPU]; rfl
  have tag : RegisterRetires e.machine 4 (calculateTag loop).instruction
      ((e.cpu.put 6 (e.cpu.reg 5 <<< 2)).advance 4) := by
    apply retire_register_write _ _ e.registers
    exact run_SHIFTIOP _ _ (e.registers.next (e.cpu.advance 4).pc) 6 5 2 .SLLI
  obtain ⟨f, p4, fCPU, fMem⟩ := e.regStep entry s4 ePC tag
  have fPC : f.cpu.pc = start.code + BitVec.ofNat 64 (storeTag loop).offset := by
    rw [fCPU, CPU.advance, pc_put, ePC, afterPC]
    rfl
  have address : f.cpu.reg 21 + (0 : BitVec 12).signExtend 64 = a.cpu.reg 21 := by
    simp [fCPU, eRegs, dCPU, cCPU, bCPU, reg_put]
  obtain ⟨g, p5, gCPU, gMem⟩ := f.store8 entry s5 fPC 21 6 0 ⟨rfl, rfl⟩ (address.symm ▸ write)
  have gPC : g.cpu.pc = start.code + BitVec.ofNat 64 (advanceOutput loop).offset := by
    rw [gCPU, CPU.advance, fPC, afterPC]
    rfl
  obtain ⟨h, p6, hCPU, hMem⟩ := g.regStep entry s6 gPC (retire_C_ADDI_exact _ _ g.registers 21 1)
  have hPC : h.cpu.pc = start.code + BitVec.ofNat 64 (jumpPayload loop).offset := by
    rw [hCPU, CPU.advance, pc_put, gPC, afterPC]
    rfl
  have target : h.cpu.pc + (jumpImmediate 24).signExtend 64 =
      start.code + BitVec.ofNat 64 (plusOne loop).offset := by
    rw [hPC]
    change _ + BitVec.ofNat 64 48 = _
    rw [afterPC]
    rfl
  have jumpAligned : Sail.BitVec.access (h.cpu.pc + (jumpImmediate 24).signExtend 64) 0 = 0#1 := by
    rw [target]
    apply pcEven_offset even
    cases loop <;> decide
  obtain ⟨i, p7, iCPU, iMem⟩ := h.jump entry s7 hPC 24 ⟨rfl, rfl⟩ jumpAligned
  have iPC : i.cpu.pc = start.code + BitVec.ofNat 64 (plusOne loop).offset := by rw [iCPU]; exact target
  have iRegs (r : Reg) : i.cpu.reg r = h.cpu.reg r := by rw [iCPU]; rfl
  obtain ⟨j, p8, jCPU, jMem⟩ := i.regStep entry s8 iPC (retire_C_ADDI_exact _ _ i.registers 5 1)
  have jPC : j.cpu.pc = start.code + BitVec.ofNat 64 (inputAddress loop).offset := by
    rw [jCPU, CPU.advance, pc_put, iPC, afterPC]
    rfl
  have sourceAddress : RegisterRetires j.machine 4 (inputAddress loop).instruction
      ((j.cpu.put 6 (j.cpu.reg 9 + j.cpu.reg 24)).advance 4) := by
    apply retire_register_write _ _ j.registers
    exact run_RTYPE _ _ (j.registers.next (j.cpu.advance 4).pc) 6 9 24 .ADD
  obtain ⟨after, p9, afterCPU, afterMem⟩ := j.regStep entry s9 jPC sourceAddress
  have o0 : observed a.cpu (subtractLength loop) = Snappy.ReadLength.RISCV64.site start.code loop.header 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  have o1 : observed b.cpu (minusOne loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 4) 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]
    rfl
  have o2 : observed c.cpu (setThreshold loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 6) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [cPC]
    rfl
  have o3 : observed d.cpu (testLength loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 10) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [dPC]
    rfl
  have o4 : observed e.cpu (calculateTag loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 14) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [ePC]
    rfl

  have o5 : observed f.cpu (storeTag loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 18) 4
      [⟨.write, a.cpu.reg 21, 1⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch f.cpu.pc 4 ++
      [⟨.write, f.cpu.reg 21 + (0 : BitVec 12).signExtend 64, 1⟩] = _
    rw [fPC, address]
    rfl
  have o6 : observed g.cpu (advanceOutput loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 22) 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [gPC]
    rfl
  have o7 : observed h.cpu (jumpPayload loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 24) 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [hPC]
    rfl
  have o8 : observed i.cpu (plusOne loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 72) 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [iPC]
    rfl
  have o9 : observed j.cpu (inputAddress loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 74) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [jPC]
    rfl
  have path9 := Path.next (o9 ▸ p9) (Path.done after.machine)
  have path8 := Path.next (o8 ▸ p8) path9
  have path7 := Path.next (o7 ▸ p7) path8
  have path6 := Path.next (o6 ▸ p6) path7
  have path5 := Path.next (o5 ▸ p5) path6
  have path4 := Path.next (o4 ▸ p4) path5
  have path3 := Path.next (o3 ▸ p3) path4
  have path2 := Path.next (o2 ▸ p2) path3
  have path1 := Path.next (o1 ▸ p1) path2
  have path0 := Path.next (o0 ▸ p0) path1
  refine ⟨after, _, ⟨path0, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩⟩
  · rw [afterCPU, CPU.advance, pc_put, jPC, afterPC]
    cases loop <;> rfl
  · simp [afterCPU, jCPU, iRegs, hCPU, gCPU, fCPU, eRegs, reg_put]
    rw [show d.cpu.reg 5#5 = _ from dCount]
    change BitVec.ofNat 64 (length - 1) + BitVec.ofNat 64 1 = _
    rw [BitVec.ofNat_add_ofNat, Nat.sub_add_cancel (by omega)]
  · simp [afterCPU, jCPU, iRegs, hCPU, gCPU, fCPU, eRegs, dCPU, cCPU, bCPU, reg_put]
  · simp [afterCPU, jCPU, iRegs, hCPU, gCPU, fCPU, eRegs, dCPU, cCPU, bCPU, reg_put]
  · intro r p5 p6 p21
    by_cases zero : r = (0 : Reg)
    · subst r; rw [reg_zero, reg_zero]
    · simp only [afterCPU, jCPU, iRegs, hCPU, gCPU, fCPU, eRegs, dCPU, cCPU, bCPU,
        reg_advance, reg_put, ite_eq_right zero, ite_eq_right p5, ite_eq_right p6, ite_eq_right p21]
  · rw [afterMem, jMem, iMem, hMem, gMem, address, fMem, eMem, dMem, cMem, bMem]
    congr 1
    rw [fCPU, reg_advance, reg_put]
    change ((e.cpu.reg 5 <<< 2).setWidth 8) = shortTag length
    rw [eRegs, dCount]
    apply BitVec.eq_of_toNat_eq
    have fits : length - 1 < 256 := by omega
    simp [shortTag, Nat.shiftLeft_eq, Nat.mod_eq_of_lt fits, Nat.mul_comm]

end Snappy.CompressBlock.RISCV64
