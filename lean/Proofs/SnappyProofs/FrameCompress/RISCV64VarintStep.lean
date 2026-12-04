import SnappyProofs.FrameCompress.RISCV64JumpControl
import SnappyProofs.FrameCompress.RISCV64Store
import EthLib.Networking.Proofs.Encoding.Varint

noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Snappy.FrameCompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event Region)
open Snappy.GetUncompressedLength.RISCV64 (retireMove)
open EthLib.Networking.Encoding.Varint

def varintTestTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 164 4, Snappy.ReadLength.RISCV64.site p.code 168 4]

def varintLastTrace (p : Placement) (address : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 188 4 [⟨.write, address, 1⟩],
   Snappy.ReadLength.RISCV64.site p.code 192 2]

def varintMoreTrace (p : Placement) (address : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 172 4,
   Snappy.ReadLength.RISCV64.site p.code 176 4 [⟨.write, address, 1⟩],
   Snappy.ReadLength.RISCV64.site p.code 180 2,
   Snappy.ReadLength.RISCV64.site p.code 182 4,
   Snappy.ReadLength.RISCV64.site p.code 186 2]

def OtherVarintRegs (before after : CPU) : Prop :=
  ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 10#5 → after.reg r = before.reg r

private theorem writeVarintByte {start : Invocation} {image : Encoder.Image} (entry : Entry image start)
    (cur : Cursor start) {offset : Nat} (r : Reg)
    (known : siteAt (reviewed offset).1 = some (reviewed offset)) (off : (reviewed offset).1 = offset)
    (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (ins : (reviewed offset).2.1.bytes.length = 4 ∧ (reviewed offset).2.2 = .STORE (0, .Regidx r, .Regidx 10, 1))
    {address : Addr} (addr : cur.cpu.reg 10 + (0#12).signExtend 64 = address)
    (owned : Writable start.place address 1) :
    ∃ after : Cursor start,
      Retires start.place.code (Snappy.ReadLength.RISCV64.site start.place.code offset 4 [⟨.write,address,1⟩])
      cur.machine after.machine ∧ after.cpu = cur.cpu.advance 4 ∧
      after.memory = cur.memory.write8 address ((cur.cpu.reg r).setWidth 8) := by
  have lanes : ∀ i < StoreWidth.byte.bytes, Writable start.place (address + BitVec.ofNat 64 i) 1 := by
    intro i hi
    have zero : i = 0 := by change i < 1 at hi; omega
    subst i
    change Writable start.place (address + 0#64) 1
    rw [BitVec.add_zero]
    exact owned
  obtain ⟨after, executes, view, mem⟩ := storeRow entry cur .byte 10 r 0 known off pc ins addr owned (.inl rfl) lanes
  exact ⟨after, executes, view, mem.trans (writeByteList_store_one _ _ _)⟩

theorem varintTest {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc94 : cur.cpu.pc = start.place.code + 164#64) :
    ∃ after : Cursor start, Path start.place.code (varintTestTrace start.place) cur.machine after.machine ∧
      after.cpu.pc = start.place.code + (if (cur.cpu.reg 5).toNat < 128 then 188 else 172) ∧
      (∀ r : Reg, r ≠ 6#5 → after.cpu.reg r = cur.cpu.reg r) ∧ after.memory = cur.memory := by
  obtain ⟨threshold, step94, thresholdCPU, thresholdMem⟩ := registerAt entry cur (site := reviewed 164)
    rfl rfl pc94 rfl rfl rfl (Snappy.Uncompress.RISCV64.retireADDI cur.machine cur.cpu cur.registers 6 0 128)
  have pc98 : threshold.cpu.pc = start.place.code + 168#64 := by
    simp [thresholdCPU, CPU.advance, CPU.put, pc94, BitVec.add_assoc]
  have target : threshold.cpu.pc + (20 : BitVec 13).signExtend 64 = start.place.code + 188#64 := by
    rw [pc98, BitVec.add_assoc]
    rfl
  let at98 := reviewed 168
  obtain ⟨after, step98, afterCPU, afterMem⟩ := branchAt entry threshold (site := at98) rfl pc98 5 6 20 .BLTU
    ⟨rfl, rfl⟩ (evenPC entry target (by decide))
  have event : wrapperObserved threshold.cpu at98 = Snappy.ReadLength.RISCV64.site start.place.code 168 4 := by
    unfold wrapperObserved Snappy.ReadLength.RISCV64.site
    rw [pc98]
    rfl
  have fell : (threshold.cpu.advance 4).pc = start.place.code + 172#64 := by
    change threshold.cpu.pc + 4#64 = _
    rw [pc98, BitVec.add_assoc]
    rfl
  have limit : threshold.cpu.reg 6 = 128 := by
    rw [thresholdCPU]
    simp [CPU.advance, CPU.put, CPU.reg]
  have kept (r : Reg) (h : r ≠ 6#5) : threshold.cpu.reg r = cur.cpu.reg r := by
    simp [thresholdCPU, CPU.advance, CPU.put, CPU.reg, h]
  refine ⟨after, .step step94 (.step (event ▸ step98) (.done _)), ?_, ?_, afterMem.trans thresholdMem⟩
  · rw [afterCPU]
    change (if branchTaken .BLTU (threshold.cpu.reg 5) (threshold.cpu.reg 6) then
      threshold.cpu.pc + (20 : BitVec 13).signExtend 64 else (threshold.cpu.advance 4).pc) = _
    rw [limit, kept 5 (by decide), target, fell]
    unfold branchTaken
    change (if decide ((cur.cpu.reg 5).toNat < 128) then start.place.code + 188#64 else start.place.code + 172#64) = _
    by_cases small : (cur.cpu.reg 5#5).toNat < 128 <;> simp [small]
  · intro r h
    rw [afterCPU]
    exact kept r h

theorem varintLast {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc118 : cur.cpu.pc = start.place.code + 188#64)
    (writable : Writable start.place (cur.cpu.reg 10) 1) :
    ∃ after : Cursor start, Path start.place.code
      (varintLastTrace start.place (cur.cpu.reg 10)) cur.machine after.machine ∧
      after.cpu.pc = start.place.code + 194#64 ∧ after.cpu.reg 10 = cur.cpu.reg 10 + 1 ∧
      OtherVarintRegs cur.cpu after.cpu ∧
      after.memory = cur.memory.write8 (cur.cpu.reg 10) ((cur.cpu.reg 5).setWidth 8) := by
  let store := reviewed 188
  have address : cur.cpu.reg 10 + (0 : BitVec 12).signExtend 64 = cur.cpu.reg 10 := BitVec.add_zero _
  obtain ⟨written, storeStep, writtenCPU, writtenMem⟩ := writeVarintByte entry cur (offset := 188)
    5 rfl rfl pc118 ⟨rfl,rfl⟩ address writable
  have pc122 : written.cpu.pc = start.place.code + 192#64 := by
    simp [writtenCPU, CPU.advance, pc118, BitVec.add_assoc]
  obtain ⟨after, added, addedCPU, addedMem⟩ := registerAt entry written (site := reviewed 192) rfl rfl
    pc122 rfl rfl rfl (retireCompressedAddImmediate written.machine written.cpu written.registers 10 1)
  refine ⟨after, .step storeStep (.step added (.done _)), ?_, ?_, ?_, ?_⟩
  · simp [addedCPU, CPU.advance, CPU.put, pc122, BitVec.add_assoc]
  · simp [addedCPU, writtenCPU, CPU.advance, CPU.put, CPU.reg]
  · intro r five six ten
    simp [addedCPU, writtenCPU, CPU.advance, CPU.put, CPU.reg, five, six, ten]
  · rw [addedMem, writtenMem]

theorem varintMore {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc102 : cur.cpu.pc = start.place.code + 172#64) (writable : Writable start.place (cur.cpu.reg 10) 1) :
    ∃ after : Cursor start, Path start.place.code
      (varintMoreTrace start.place (cur.cpu.reg 10)) cur.machine after.machine ∧
      after.cpu.pc = start.place.code + 164#64 ∧ after.cpu.reg 10 = cur.cpu.reg 10 + 1 ∧
      after.cpu.reg 5 = cur.cpu.reg 5 >>> 7 ∧ OtherVarintRegs cur.cpu after.cpu ∧
      after.memory = cur.memory.write8 (cur.cpu.reg 10) ((cur.cpu.reg 5 ||| 128).setWidth 8) := by
  obtain ⟨flag, step102, flagCPU, flagMem⟩ := registerAt entry cur (site := reviewed 172) rfl rfl pc102 rfl rfl rfl
    (retireOrImmediate cur.machine cur.cpu cur.registers 6 5 128)
  have pc106 : flag.cpu.pc = start.place.code + 176#64 := by simp [flagCPU, CPU.advance, CPU.put, pc102, BitVec.add_assoc]
  have address : flag.cpu.reg 10 + (0 : BitVec 12).signExtend 64 = cur.cpu.reg 10 := by
    simp [flagCPU, CPU.advance, CPU.put, CPU.reg]
  let store := reviewed 176
  obtain ⟨written, step106, writtenCPU, writtenMem⟩ := writeVarintByte entry flag (offset := 176)
    6 rfl rfl pc106 ⟨rfl,rfl⟩ address writable
  have pc110 : written.cpu.pc = start.place.code + 180#64 := by
    simp [writtenCPU, CPU.advance, pc106, BitVec.add_assoc]
  obtain ⟨added, step110, addedCPU, addedMem⟩ := registerAt entry written (site := reviewed 180) rfl rfl
    pc110 rfl rfl rfl (retireCompressedAddImmediate written.machine written.cpu written.registers 10 1)
  have pc112 : added.cpu.pc = start.place.code + 182#64 := by
    simp [addedCPU, CPU.advance, CPU.put, pc110, BitVec.add_assoc]
  obtain ⟨shifted, step112, shiftedCPU, shiftedMem⟩ := registerAt entry added (site := reviewed 182) rfl rfl
    pc112 rfl rfl rfl (retireShiftRight added.machine added.cpu added.registers 5 5 7)
  have pc116 : shifted.cpu.pc = start.place.code + 186#64 := by
    simp [shiftedCPU, CPU.advance, CPU.put, pc112, BitVec.add_assoc]
  have target : shifted.cpu.pc + ((-22 : BitVec 21).signExtend 64) = start.place.code + 164#64 := by
    rw [pc116, BitVec.add_assoc]
    rfl
  obtain ⟨after, step116, afterCPU, afterMem⟩ := registerAt entry shifted (site := reviewed 186) rfl rfl pc116
    rfl rfl rfl (jumpRegisters entry shifted (-11) (-22) rfl (evenPC entry target (by decide)))
  refine ⟨after, .step step102 (.step step106 (.step step110 (.step step112 (.step step116 (.done _))))),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [afterCPU]
    exact target
  · simp [afterCPU, shiftedCPU, addedCPU, writtenCPU, flagCPU, CPU.advance, CPU.put, CPU.reg]
  · simp [afterCPU, shiftedCPU, addedCPU, writtenCPU, flagCPU, CPU.advance, CPU.put, CPU.reg]
  · intro r five six ten
    simp [afterCPU, shiftedCPU, addedCPU, writtenCPU, flagCPU, CPU.advance, CPU.put, CPU.reg, five, six, ten]
  · rw [afterMem, shiftedMem, addedMem, writtenMem, flagMem, flagCPU]
    rfl

end Snappy.FrameCompress.RISCV64
