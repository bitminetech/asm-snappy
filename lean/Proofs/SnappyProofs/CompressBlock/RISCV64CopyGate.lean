import SnappyProofs.CompressBlock.RISCV64CopyTwo
import SnappyProofs.CompressBlock.RISCV64HeaderWidePrefix

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event pcEven_offset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

inductive CopyGate where
  | chunk
  | split

def CopyGate.offset : CopyGate → Nat
  | .chunk => 450
  | .split => 486

def CopyGate.limit : CopyGate → Nat
  | .chunk => 68
  | .split => 65

def CopyGate.target : CopyGate → Nat
  | .chunk => 486
  | .split => 520

def CopyGate.displacement : CopyGate → BitVec 13
  | .chunk => 32
  | .split => 30

def CopyGate.tags : CopyGate → CopyTwoCode
  | .chunk => .full
  | .split => .split

private def thresholdValue : CopyGate → BitVec 12
  | .chunk => 68
  | .split => 64

private def leftOperand : CopyGate → Reg
  | .chunk => 29
  | .split => 5

private def rightOperand : CopyGate → Reg
  | .chunk => 5
  | .split => 29

private def comparison : CopyGate → bop
  | .chunk => .BLTU
  | .split => .BGEU

private def loadLimit : CopyGate → Site
  | .chunk => ⟨450, .base 0x04400293, .ITYPE (68, .Regidx 0, .Regidx 5, .ADDI)⟩
  | .split => ⟨486, .base 0x04000293, .ITYPE (64, .Regidx 0, .Regidx 5, .ADDI)⟩

private def guardLength : CopyGate → Site
  | .chunk => ⟨454, .base 0x025ee063, .BTYPE (32, .Regidx 5, .Regidx 29, .BLTU)⟩
  | .split => ⟨490, .base 0x01d2ff63, .BTYPE (30, .Regidx 29, .Regidx 5, .BGEU)⟩

private theorem gateRows (gate : CopyGate) :
    siteAt (loadLimit gate).offset = some (loadLimit gate) ∧
    (loadLimit gate).offset = gate.offset ∧ (loadLimit gate).encoding.bytes.length = 4 ∧
    (loadLimit gate).instruction = .ITYPE (thresholdValue gate, .Regidx 0, .Regidx 5, .ADDI) ∧
    siteAt (guardLength gate).offset = some (guardLength gate) ∧
    (guardLength gate).offset = gate.offset + 4 ∧ (guardLength gate).encoding.bytes.length = 4 ∧
    (guardLength gate).instruction = .BTYPE
      (gate.displacement, .Regidx (rightOperand gate), .Regidx (leftOperand gate), comparison gate) := by
  cases gate <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl
@[simp] private theorem reg_changePC (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc} : CPU).reg r = s.reg r := rfl

private theorem pcAdd (base : Addr) (offset width : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 width =
      base + BitVec.ofNat 64 (offset + width) := by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

def copyGateTrace (code : Addr) (gate : CopyGate) : List Event :=
  [Snappy.ReadLength.RISCV64.site code gate.offset 4, Snappy.ReadLength.RISCV64.site code (gate.offset + 4) 4]

theorem ownsCopyGate (start : Call) (gate : CopyGate) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (copyGateTrace start.code gate) :=
  ownsInstructions start.code [(gate.offset, 4), (gate.offset + 4, 4)] _ past

private theorem gateTaken (cpu : CPU) (gate : CopyGate) (length : Nat) (fits : length ≤ 65536)
    (count : cpu.reg 29 = BitVec.ofNat 64 length)
    (limit : cpu.reg 5 = (thresholdValue gate).signExtend 64) :
    branchTaken (comparison gate) (cpu.reg (leftOperand gate)) (cpu.reg (rightOperand gate)) =
      decide (length < gate.limit) := by
  have countNat : (cpu.reg 29).toNat = length := by
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  cases gate
  · change decide ((cpu.reg 29).toNat < (cpu.reg 5).toNat) = decide (length < 68)
    rw [countNat, limit]
    rfl
  · change decide ((cpu.reg 29).toNat ≤ (cpu.reg 5).toNat) = decide (length < 65)
    rw [countNat, limit]
    simp only [show ((thresholdValue .split).signExtend 64).toNat = 64 by decide]
    by_cases inside : length < 65
    · rw [decide_eq_true (by omega : length ≤ 64), decide_eq_true inside]
    · rw [decide_eq_false (by omega : ¬length ≤ 64), decide_eq_false inside]

/-- The copy emitter checks whether to output a full 64-byte chunk or
a 60-byte split, preserving all live counters and the write cursor. -/
theorem gateCopy {start : Call} (entry : Entry image start) (a : Cursor start)
    (gate : CopyGate) (length : Nat) (fits : length ≤ 65536)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 gate.offset) (count : a.cpu.reg 29 = BitVec.ofNat 64 length) :
    ∃ after : Cursor start, Path image start.code (copyGateTrace start.code gate) a.machine after.machine ∧
      after.cpu.pc = start.code + BitVec.ofNat 64 (if length < gate.limit then gate.target else gate.offset + 8) ∧
      (∀ r, r ≠ 5 → after.cpu.reg r = a.cpu.reg r) ∧ after.memory = a.memory := by
  obtain ⟨loadRow, loadOff, loadWidth, loadOp, branchRow, branchOff, branchWidth, branchOp⟩ := gateRows gate
  have atLoad : a.cpu.pc = start.code + BitVec.ofNat 64 (loadLimit gate).offset := by rwa [loadOff]
  have prepare : RegisterRetires a.machine (loadLimit gate).encoding.bytes.length (loadLimit gate).instruction
      ((a.cpu.put 5 ((thresholdValue gate).signExtend 64)).advance 4) := by
    rw [loadWidth, loadOp]
    exact retireImmediateConstant a 5 (thresholdValue gate)
  obtain ⟨b, first, bCPU, bMem⟩ := a.regStep entry loadRow atLoad prepare
    (scope := scopeDataEmpty (by rw [loadOp]; rfl))
  have bPC : b.cpu.pc = start.code + BitVec.ofNat 64 (guardLength gate).offset := by
    rw [bCPU, CPU.advance, pc_put, pc, branchOff, pcAdd]
  have target : b.cpu.pc + gate.displacement.signExtend 64 = start.code + BitVec.ofNat 64 gate.target := by
    rw [bPC]
    cases gate <;> rw [BitVec.add_assoc] <;> rfl
  have aligned : Sail.BitVec.access (b.cpu.pc + gate.displacement.signExtend 64) 0 = 0#1 := by
    have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
    rw [target]
    apply pcEven_offset even
    cases gate <;> decide
  obtain ⟨after, second, finalCPU, finalMem⟩ := b.branch entry branchRow bPC
    (leftOperand gate) (rightOperand gate) gate.displacement (comparison gate) ⟨branchWidth, branchOp⟩ aligned
  have e0 : observed a.cpu (loadLimit gate) = Snappy.ReadLength.RISCV64.site start.code gate.offset 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc, loadWidth, loadOp]
    rfl
  have e1 : observed b.cpu (guardLength gate) = Snappy.ReadLength.RISCV64.site start.code (gate.offset + 4) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC, branchOff, branchWidth, branchOp]
    rfl
  have bCount : b.cpu.reg 29 = BitVec.ofNat 64 length := by
    rw [bCPU, reg_advance, reg_put]
    exact count
  have bLimit : b.cpu.reg 5 = (thresholdValue gate).signExtend 64 := by simp [bCPU, reg_put]
  refine ⟨after, .next (e0 ▸ first) (.next (e1 ▸ second) (.done _)), ?_, ?_, finalMem.trans bMem⟩
  · have next : (b.cpu.advance 4).pc = start.code + BitVec.ofNat 64 (gate.offset + 8) := by
      rw [CPU.advance, bPC, branchOff, pcAdd]
    rw [finalCPU, gateTaken b.cpu gate length fits bCount bLimit, target, next]
    by_cases inside : length < gate.limit <;> simp [inside]
  · intro r p5
    have saved : after.cpu.reg r = b.cpu.reg r :=
      (congrArg (fun s : CPU => s.reg r) finalCPU).trans (reg_changePC _ _ _)
    rw [saved]
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p5]

end Snappy.CompressBlock.RISCV64
