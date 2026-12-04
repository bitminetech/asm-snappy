import SnappyProofs.Compress.RISCV64PlacementRegs
import SnappyProofs.Compress.RISCV64Store
import EthLib.Networking.Proofs.Encoding.Varint

noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region)
open Snappy.GetUncompressedLength.RISCV64 (retireMove)
open EthLib.Networking.Encoding.Varint

def varintStartTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 74 2,
   Snappy.ReadLength.RISCV64.site p.code 88 4,
   Snappy.ReadLength.RISCV64.site p.code 92 2]

def varintTestTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 94 4, Snappy.ReadLength.RISCV64.site p.code 98 4]

def varintLastTrace (p : Placement) (address : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 118 4 [⟨.write, address, 1⟩],
   Snappy.ReadLength.RISCV64.site p.code 122 2]

def varintMoreTrace (p : Placement) (address : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 102 4,
   Snappy.ReadLength.RISCV64.site p.code 106 4 [⟨.write, address, 1⟩],
   Snappy.ReadLength.RISCV64.site p.code 110 2,
   Snappy.ReadLength.RISCV64.site p.code 112 4,
   Snappy.ReadLength.RISCV64.site p.code 116 2]

def OtherVarintRegs (before after : CPU) : Prop :=
  ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 10#5 → after.reg r = before.reg r

theorem varintStart {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc74 : cur.cpu.pc = start.place.code + 74#64) (regs : SuccessRegisters start.place cur.cpu) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code (varintStartTrace start.place) cur.machine after.machine ∧
      after.cpu.pc = start.place.code + 94#64 ∧ after.cpu.reg 10 = start.place.outputPayload.base ∧
      after.cpu.reg 5 = BitVec.ofNat 64 start.place.bytes.length ∧ OtherVarintRegs cur.cpu after.cpu ∧
      after.memory = cur.memory := by
  have target : cur.cpu.pc + (14 : BitVec 21).signExtend 64 = start.place.code + 88#64 := by
    rw [pc74, BitVec.add_assoc]
    rfl
  obtain ⟨jumped, step74, jumpCPU, jumpMem⟩ := registerAt entry cur (site := reviewed 74) rfl rfl pc74 rfl rfl rfl
    (jumpRegisters entry cur 7 14 rfl (evenPC entry target (by decide)))
  have pc88 : jumped.cpu.pc = start.place.code + 88#64 := by rw [jumpCPU]; exact target
  obtain ⟨addr, step88, addrCPU, addrMem⟩ := registerAt entry jumped (site := reviewed 88) rfl rfl pc88 rfl rfl rfl
    (Snappy.Uncompress.RISCV64.retireADDI jumped.machine jumped.cpu jumped.registers 10 20 24)
  have pc92 : addr.cpu.pc = start.place.code + 92#64 := by
    simp [addrCPU, CPU.advance, CPU.put, pc88, BitVec.add_assoc]
  obtain ⟨after, step92, afterCPU, afterMem⟩ := registerAt entry addr (site := reviewed 92) rfl rfl pc92 rfl rfl rfl
    (retireMove addr.machine addr.cpu addr.registers 5 18)
  refine ⟨after, .next step74 (.next step88 (.next step92 (.done _))), ?_, ?_, ?_, ?_,
    afterMem.trans (addrMem.trans jumpMem)⟩
  · simp [afterCPU, CPU.advance, CPU.put, pc92, BitVec.add_assoc]
  · have result : addr.cpu.reg 10#5 = start.place.outputPayload.base := by
      have output : cur.cpu.gprs 20#5 = start.place.output.base := by simpa [CPU.reg] using regs.output
      simp [addrCPU, jumpCPU, CPU.advance, CPU.put, CPU.reg, output, Placement.outputPayload]
    change after.cpu.reg 10#5 = _
    simpa [afterCPU, CPU.advance, CPU.put, CPU.reg] using result
  · have cnt : cur.cpu.gprs 18#5 = BitVec.ofNat 64 start.place.bytes.length := by
      simpa [CPU.reg] using regs.count
    simp [afterCPU, addrCPU, jumpCPU, CPU.advance, CPU.put, CPU.reg, cnt]
  · intro r five _ ten
    simp [afterCPU, addrCPU, jumpCPU, CPU.advance, CPU.put, CPU.reg, five, ten]

theorem varintTest {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc94 : cur.cpu.pc = start.place.code + 94#64) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code (varintTestTrace start.place) cur.machine after.machine ∧
      after.cpu.pc = start.place.code + (if (cur.cpu.reg 5).toNat < 128 then 118 else 102) ∧
      (∀ r : Reg, r ≠ 6#5 → after.cpu.reg r = cur.cpu.reg r) ∧ after.memory = cur.memory := by
  obtain ⟨threshold, step94, thresholdCPU, thresholdMem⟩ := registerAt entry cur (site := reviewed 94)
    rfl rfl pc94 rfl rfl rfl (Snappy.Uncompress.RISCV64.retireADDI cur.machine cur.cpu cur.registers 6 0 128)
  have pc98 : threshold.cpu.pc = start.place.code + 98#64 := by
    simp [thresholdCPU, CPU.advance, CPU.put, pc94, BitVec.add_assoc]
  have target : threshold.cpu.pc + (20 : BitVec 13).signExtend 64 = start.place.code + 118#64 := by
    rw [pc98, BitVec.add_assoc]
    rfl
  let at98 := reviewed 98
  obtain ⟨after, step98, afterCPU, afterMem⟩ := branchAt entry threshold (site := at98) rfl pc98 5 6 20 .BLTU
    ⟨rfl, rfl⟩ (evenPC entry target (by decide))
  have event : observed threshold.cpu at98 = Snappy.ReadLength.RISCV64.site start.place.code 98 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc98]
    rfl
  have fell : (threshold.cpu.advance 4).pc = start.place.code + 102#64 := by
    change threshold.cpu.pc + 4#64 = _
    rw [pc98, BitVec.add_assoc]
    rfl
  have limit : threshold.cpu.reg 6 = 128 := by
    rw [thresholdCPU]
    simp [CPU.advance, CPU.put, CPU.reg]
  have kept (r : Reg) (h : r ≠ 6#5) : threshold.cpu.reg r = cur.cpu.reg r := by
    simp [thresholdCPU, CPU.advance, CPU.put, CPU.reg, h]
  refine ⟨after, .next step94 (.next (event ▸ step98) (.done _)), ?_, ?_, afterMem.trans thresholdMem⟩
  · rw [afterCPU]
    change (if branchTaken .BLTU (threshold.cpu.reg 5) (threshold.cpu.reg 6) then
      threshold.cpu.pc + (20 : BitVec 13).signExtend 64 else (threshold.cpu.advance 4).pc) = _
    rw [limit, kept 5 (by decide), target, fell]
    unfold branchTaken
    change (if decide ((cur.cpu.reg 5).toNat < 128) then start.place.code + 118#64 else start.place.code + 102#64) = _
    by_cases small : (cur.cpu.reg 5#5).toNat < 128 <;> simp [small]
  · intro r h
    rw [afterCPU]
    exact kept r h

theorem varintLast {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc118 : cur.cpu.pc = start.place.code + 118#64)
    (writable : Writable start.place (cur.cpu.reg 10) 1) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code
      (varintLastTrace start.place (cur.cpu.reg 10)) cur.machine after.machine ∧
      after.cpu.pc = start.place.code + 124#64 ∧ after.cpu.reg 10 = cur.cpu.reg 10 + 1 ∧
      OtherVarintRegs cur.cpu after.cpu ∧
      after.memory = cur.memory.write8 (cur.cpu.reg 10) ((cur.cpu.reg 5).setWidth 8) := by
  let store := reviewed 118
  have address : cur.cpu.reg 10 + (0 : BitVec 12).signExtend 64 = cur.cpu.reg 10 := BitVec.add_zero _
  obtain ⟨written, storeStep, writtenCPU, writtenMem⟩ := store8At entry cur (site := store) rfl pc118 10 5 0
    ⟨rfl, rfl⟩ (address.symm ▸ writable)
  have event : observed cur.cpu store = Snappy.ReadLength.RISCV64.site start.place.code 118 4
      [⟨.write, cur.cpu.reg 10, 1⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc118]
    change _ ++ ([⟨.write, cur.cpu.reg 10 + (0 : BitVec 12).signExtend 64, 1⟩] : Event) = _
    rw [address]
    rfl
  have pc122 : written.cpu.pc = start.place.code + 122#64 := by
    simp [writtenCPU, CPU.advance, pc118, BitVec.add_assoc]
  obtain ⟨after, added, addedCPU, addedMem⟩ := registerAt entry written (site := reviewed 122) rfl rfl
    pc122 rfl rfl rfl (retireCompressedAddImmediate written.machine written.cpu written.registers 10 1)
  refine ⟨after, .next (event ▸ storeStep) (.next added (.done _)), ?_, ?_, ?_, ?_⟩
  · simp [addedCPU, CPU.advance, CPU.put, pc122, BitVec.add_assoc]
  · simp [addedCPU, writtenCPU, CPU.advance, CPU.put, CPU.reg]
  · intro r five six ten
    simp [addedCPU, writtenCPU, CPU.advance, CPU.put, CPU.reg, five, six, ten]
  · rw [addedMem, writtenMem, address]

theorem varintMore {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc102 : cur.cpu.pc = start.place.code + 102#64) (writable : Writable start.place (cur.cpu.reg 10) 1) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code
      (varintMoreTrace start.place (cur.cpu.reg 10)) cur.machine after.machine ∧
      after.cpu.pc = start.place.code + 94#64 ∧ after.cpu.reg 10 = cur.cpu.reg 10 + 1 ∧
      after.cpu.reg 5 = cur.cpu.reg 5 >>> 7 ∧ OtherVarintRegs cur.cpu after.cpu ∧
      after.memory = cur.memory.write8 (cur.cpu.reg 10) ((cur.cpu.reg 5 ||| 128).setWidth 8) := by
  obtain ⟨flag, step102, flagCPU, flagMem⟩ := registerAt entry cur (site := reviewed 102) rfl rfl pc102 rfl rfl rfl
    (retireOrImmediate cur.machine cur.cpu cur.registers 6 5 128)
  have pc106 : flag.cpu.pc = start.place.code + 106#64 := by simp [flagCPU, CPU.advance, CPU.put, pc102, BitVec.add_assoc]
  have address : flag.cpu.reg 10 + (0 : BitVec 12).signExtend 64 = cur.cpu.reg 10 := by
    simp [flagCPU, CPU.advance, CPU.put, CPU.reg]
  let store := reviewed 106
  obtain ⟨written, step106, writtenCPU, writtenMem⟩ := store8At entry flag (site := store) rfl pc106 10 6 0
    ⟨rfl, rfl⟩ (address.symm ▸ writable)
  have event : observed flag.cpu store = Snappy.ReadLength.RISCV64.site start.place.code 106 4
      [⟨.write, cur.cpu.reg 10, 1⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc106]
    change _ ++ ([⟨.write, flag.cpu.reg 10 + (0 : BitVec 12).signExtend 64, 1⟩] : Event) = _
    rw [address]
    rfl
  have pc110 : written.cpu.pc = start.place.code + 110#64 := by
    simp [writtenCPU, CPU.advance, pc106, BitVec.add_assoc]
  obtain ⟨added, step110, addedCPU, addedMem⟩ := registerAt entry written (site := reviewed 110) rfl rfl
    pc110 rfl rfl rfl (retireCompressedAddImmediate written.machine written.cpu written.registers 10 1)
  have pc112 : added.cpu.pc = start.place.code + 112#64 := by
    simp [addedCPU, CPU.advance, CPU.put, pc110, BitVec.add_assoc]
  obtain ⟨shifted, step112, shiftedCPU, shiftedMem⟩ := registerAt entry added (site := reviewed 112) rfl rfl
    pc112 rfl rfl rfl (retireShiftRight added.machine added.cpu added.registers 5 5 7)
  have pc116 : shifted.cpu.pc = start.place.code + 116#64 := by
    simp [shiftedCPU, CPU.advance, CPU.put, pc112, BitVec.add_assoc]
  have target : shifted.cpu.pc + ((-22 : BitVec 21).signExtend 64) = start.place.code + 94#64 := by
    rw [pc116, BitVec.add_assoc]
    rfl
  obtain ⟨after, step116, afterCPU, afterMem⟩ := registerAt entry shifted (site := reviewed 116) rfl rfl pc116
    rfl rfl rfl (jumpRegisters entry shifted (-11) (-22) rfl (evenPC entry target (by decide)))
  refine ⟨after, .next step102 (.next (event ▸ step106) (.next step110 (.next step112 (.next step116 (.done _))))),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [afterCPU]
    exact target
  · simp [afterCPU, shiftedCPU, addedCPU, writtenCPU, flagCPU, CPU.advance, CPU.put, CPU.reg]
  · simp [afterCPU, shiftedCPU, addedCPU, writtenCPU, flagCPU, CPU.advance, CPU.put, CPU.reg]
  · intro r five six ten
    simp [afterCPU, shiftedCPU, addedCPU, writtenCPU, flagCPU, CPU.advance, CPU.put, CPU.reg, five, six, ten]
  · rw [afterMem, shiftedMem, addedMem, writtenMem, flagMem, address, flagCPU]
    rfl

end Snappy.Compress.RISCV64
