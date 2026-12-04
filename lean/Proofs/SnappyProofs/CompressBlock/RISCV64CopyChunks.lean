import SnappyProofs.CompressBlock.RISCV64CopyGate

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event pcEven_offset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

def CopyGate.payload : CopyGate → Nat
  | .chunk => 64
  | .split => 60

def CopyGate.tag : CopyGate → BitVec 12
  | .chunk => 254
  | .split => 238

def CopyGate.afterChunk : CopyGate → Nat
  | .chunk => 450
  | .split => 520

private def loadTag : CopyGate → Site
  | .chunk => ⟨458, .base 0x0fe00293, .ITYPE (254, .Regidx 0, .Regidx 5, .ADDI)⟩
  | .split => ⟨494, .base 0x0ee00293, .ITYPE (238, .Regidx 0, .Regidx 5, .ADDI)⟩
private def removeChunk : CopyGate → Site
  | .chunk => ⟨480, .base 0xfc0e8e93, .ITYPE (-64, .Regidx 29, .Regidx 29, .ADDI)⟩
  | .split => ⟨516, .base 0xfc4e8e93, .ITYPE (-60, .Regidx 29, .Regidx 29, .ADDI)⟩
private def repeatChunk : Site := ⟨484, .compressed 0xbff9, .C_J (-17)⟩
private theorem repeatRow : siteAt repeatChunk.offset = some repeatChunk := rfl

private def removed : CopyGate → BitVec 12
  | .chunk => -64
  | .split => -60

private theorem chunkRows (gate : CopyGate) :
    siteAt (loadTag gate).offset = some (loadTag gate) ∧
    (loadTag gate).offset = gate.offset + 8 ∧
    (loadTag gate).encoding.bytes.length = 4 ∧
    (loadTag gate).instruction = .ITYPE (gate.tag, .Regidx 0, .Regidx 5, .ADDI) ∧
    siteAt (removeChunk gate).offset = some (removeChunk gate) ∧
    (removeChunk gate).offset = gate.tags.offset + 18 ∧
    (removeChunk gate).encoding.bytes.length = 4 ∧
    (removeChunk gate).instruction = .ITYPE (removed gate, .Regidx 29, .Regidx 29, .ADDI) := by
  cases gate <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl
@[simp] private theorem reg_changePC (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc} : CPU).reg r = s.reg r := rfl

private theorem pcAdd (base : Addr) (offset width : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 width =
      base + BitVec.ofNat 64 (offset + width) := by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

private def chunkReturnTrace (code : Addr) : CopyGate → List Event
  | .chunk => [Snappy.ReadLength.RISCV64.site code 484 2]
  | .split => []

def chunkTrace (start : Call) (gate : CopyGate) (dest : Addr) : List Event :=
  Snappy.ReadLength.RISCV64.site start.code (gate.offset + 8) 4 ::
    (copyTwoTrace start gate.tags dest ++
      (Snappy.ReadLength.RISCV64.site start.code (gate.tags.offset + 18) 4 :: chunkReturnTrace start.code gate))

private theorem advanceChunkLoop {start : Call} (entry : Entry image start) (a : Cursor start) (gate : CopyGate)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 (gate.tags.offset + 18 + 4)) :
    ∃ after : Cursor start, Path image start.code (chunkReturnTrace start.code gate) a.machine after.machine ∧
      after.cpu.pc = start.code + BitVec.ofNat 64 gate.afterChunk ∧
      (∀ r, after.cpu.reg r = a.cpu.reg r) ∧ after.memory = a.memory := by
  cases gate
  · have target : a.cpu.pc + (jumpImmediate (-17)).signExtend 64 = start.code + 450#64 := by
      rw [pc]
      change start.code + 484#64 + (-34#64) = _
      rw [BitVec.add_assoc]
      rfl
    have aligned : Sail.BitVec.access (a.cpu.pc + (jumpImmediate (-17)).signExtend 64) 0 = 0#1 := by
      rw [target]
      have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
      exact pcEven_offset even (by decide)
    obtain ⟨after, step, finalCPU, finalMem⟩ := a.jump entry repeatRow pc (-17) ⟨rfl, rfl⟩ aligned
    have fetched : observed a.cpu repeatChunk = Snappy.ReadLength.RISCV64.site start.code 484 2 := by
      unfold observed Snappy.ReadLength.RISCV64.site
      rw [pc]
      rfl
    have retirement : Retirement image start.code (Snappy.ReadLength.RISCV64.site start.code 484 2)
        a.machine after.machine := fetched ▸ step
    refine ⟨after, .next retirement (.done _), ?_, ?_, finalMem⟩
    · rw [finalCPU]; exact target
    · intro r
      exact (congrArg (fun s : CPU => s.reg r) finalCPU).trans (reg_changePC _ _ _)
  · exact ⟨a, .done _, pc, fun _ => rfl, rfl⟩

theorem ownsChunk (start : Call) (gate : CopyGate) (dest : Addr) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (chunkTrace start gate dest) := by
  have first := ownsInstructions start.code [(gate.offset + 8, 4)] (fun a => Borrowed start a 1) past
  apply OwnsEvents.append first
  apply OwnsEvents.append (ownCopyTwo start gate.tags dest _)
  cases gate
  · exact ownsInstructions start.code [(480, 4), (484, 2)] _ _
  · exact ownsInstructions start.code [(516, 4)] _ _

structure ChunkWritten (start : Call) (before after : Cursor start) (gate : CopyGate) (length : Nat) : Prop where
  ran : Path image start.code (chunkTrace start gate (before.cpu.reg 21)) before.machine after.machine
  pc : after.cpu.pc = start.code + BitVec.ofNat 64 gate.afterChunk
  remaining : after.cpu.reg 29 = BitVec.ofNat 64 (length - gate.payload)
  output : after.cpu.reg 21 = before.cpu.reg 21 + 3#64
  preserved : ∀ r, r ≠ 5 → r ≠ 21 → r ≠ 29 → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = copyTwoMemory before.memory (before.cpu.reg 21) (gate.tag.setWidth 8) (before.cpu.reg 28)

/-- Emit the selected constant-size copy and debit its length from
the remaining logical match bytes. -/
theorem writeChunk {start : Call} (entry : Entry image start) (a : Cursor start) (gate : CopyGate)
    (length : Nat) (enough : gate.payload ≤ length)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 (gate.offset + 8)) (count : a.cpu.reg 29 = BitVec.ofNat 64 length)
    (room : start.targetRegion.contains (a.cpu.reg 21) 3) :
    ∃ after : Cursor start, ChunkWritten start a after gate length := by
  obtain ⟨row0, off0, width0, op0, row1, off1, width1, op1⟩ := chunkRows gate
  have tagPC : a.cpu.pc = start.code + BitVec.ofNat 64 (loadTag gate).offset := by rwa [off0]
  have prepare : RegisterRetires a.machine (loadTag gate).encoding.bytes.length (loadTag gate).instruction
      ((a.cpu.put 5 (gate.tag.signExtend 64)).advance 4) := by
    rw [width0, op0]
    exact retireImmediateConstant a 5 gate.tag
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry row0 tagPC prepare
    (scope := scopeDataEmpty (by rw [op0]; rfl))
  have bPC : b.cpu.pc = start.code + BitVec.ofNat 64 gate.tags.offset := by
    rw [bCPU, CPU.advance, pc_put, pc, pcAdd]
    cases gate <;> rfl
  have bOut : b.cpu.reg 21 = a.cpu.reg 21 := by simp [bCPU, reg_put]
  obtain ⟨c, stores, cPC, cOut, cRegs, cMem⟩ := storeCopyTwo entry b gate.tags bPC (bOut.symm ▸ room)
  have debitPC : c.cpu.pc = start.code + BitVec.ofNat 64 (removeChunk gate).offset := by rwa [off1]
  have debit : RegisterRetires c.machine (removeChunk gate).encoding.bytes.length (removeChunk gate).instruction
      ((c.cpu.put 29 (c.cpu.reg 29 + (removed gate).signExtend 64)).advance 4) := by
    rw [width1, op1]
    apply retire_register_write _ _ c.registers
    exact run_ITYPE _ _ (c.registers.next (c.cpu.advance 4).pc) 29 29 (removed gate) .ADDI
  obtain ⟨d, p2, dCPU, dMem⟩ := c.regStep entry row1 debitPC debit
    (scope := scopeDataEmpty (by rw [op1]; rfl))
  have dPC : d.cpu.pc = start.code + BitVec.ofNat 64 (gate.tags.offset + 18 + 4) := by
    rw [dCPU, CPU.advance, pc_put, cPC, pcAdd]
  obtain ⟨after, finished, finalPC, finalKeep, finalMem⟩ := advanceChunkLoop entry d gate dPC
  have t0 : observed a.cpu (loadTag gate) = Snappy.ReadLength.RISCV64.site start.code (gate.offset + 8) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc, width0, op0]
    rfl
  have t2 : observed c.cpu (removeChunk gate) =
      Snappy.ReadLength.RISCV64.site start.code (gate.tags.offset + 18) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [cPC, width1, op1]
    rfl
  have remove : Retirement image start.code (Snappy.ReadLength.RISCV64.site start.code (gate.tags.offset + 18) 4)
      c.machine d.machine := t2 ▸ p2
  rw [bOut] at stores
  refine ⟨after, ⟨.next (t0 ▸ p0) (Path.append stores (.next remove finished)), finalPC, ?_, ?_, ?_, ?_⟩⟩
  · have original : c.cpu.reg 29 = BitVec.ofNat 64 length := by
      rw [cRegs 29 (by decide) (by decide)]
      simpa [bCPU, reg_put] using count
    rw [finalKeep, dCPU, reg_advance, reg_put]
    change c.cpu.reg 29 + (removed gate).signExtend 64 = _
    rw [original]
    have partition : BitVec.ofNat 64 (length - gate.payload) + BitVec.ofNat 64 gate.payload =
        BitVec.ofNat 64 length := by
      rw [BitVec.ofNat_add_ofNat, Nat.sub_add_cancel enough]
    rw [← partition, BitVec.add_assoc]
    have cancels : BitVec.ofNat 64 gate.payload + (removed gate).signExtend 64 = 0#64 := by
      cases gate <;> decide
    rw [cancels, BitVec.add_zero]
  · rw [finalKeep, dCPU, reg_advance, reg_put]
    exact cOut.trans (congrArg (· + 3#64) bOut)
  · intro r p5 p21 p29
    rw [finalKeep]
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [dCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p29, cRegs r p5 p21,
        bCPU, ite_eq_right p5]
  · rw [finalMem, dMem, cMem, bMem, bOut]
    have tagReg : b.cpu.reg gate.tags.tag = gate.tag.signExtend 64 := by
      have tag : gate.tags.tag = 5 := by cases gate <;> rfl
      simp [tag, bCPU, reg_put]
    have distance : b.cpu.reg 28 = a.cpu.reg 28 := by simp [bCPU, reg_put]
    rw [tagReg, distance]
    cases gate <;> rfl

end Snappy.CompressBlock.RISCV64
