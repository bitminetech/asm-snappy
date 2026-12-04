import SnappyProofs.CompressBlock.RISCV64RefreshGate
import SnappyProofs.CompressBlock.RISCV64LoadWindow

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event containsOffset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

inductive RefreshHash where
  | prior
  | active
  | retry

def RefreshHash.window : RefreshHash → Window
  | .prior => .refreshPrior
  | .active => .refreshCurrent
  | .retry => .resume

def RefreshHash.slot : RefreshHash → HashSlot
  | .prior => .beforeRefresh
  | .active => .refresh
  | .retry => .retry

private theorem RefreshHash.link (r : RefreshHash) :
    r.window.offset + 38 = r.slot.offset ∧ r.window.result = r.slot.input := by
  cases r <;> exact ⟨rfl, rfl⟩

def refreshHashTrace (start : Call) (kind : RefreshHash) (index : Nat) : List Event :=
  windowTrace start.code kind.window (start.source + BitVec.ofNat 64 index) ++ hashTrace start.code kind.slot

structure RefreshedWord (start : Call) (before after : Cursor start) (kind : RefreshHash)
    (level index : Nat) : Prop where
  ran : Path image start.code (refreshHashTrace start kind index) before.machine after.machine
  pc : after.cpu.pc = start.code + BitVec.ofNat 64 (kind.slot.offset + 8)
  hash : after.cpu.reg kind.slot.output = (hashValue (wordAt start index) level).zeroExtend 64
  word : kind.window.result ≠ kind.slot.output →
    after.cpu.reg kind.window.result = (wordAt start index).zeroExtend 64
  keeps : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ kind.window.result → r ≠ kind.slot.output → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory
  owns : ∀ past, OwnsEvents (fun a => Borrowed start a 1) past (refreshHashTrace start kind index)

/-- Fetch a four-byte source word and its two-instruction hash at one
of the three actual post-match window sites. -/
theorem refreshWindow {start : Call} (entry : Entry image start) (a : Cursor start)
    (kind : RefreshHash) (index level : Nat) (valid : level ≤ 6) (fits : index + 4 ≤ start.input.length)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 kind.window.offset)
    (source : a.cpu.reg 9 = start.source) (atIndex : a.cpu.reg kind.window.index = BitVec.ofNat 64 index)
    (multiplier : a.cpu.reg 27 = 0x1e35a7bd#64) (shift : a.cpu.reg 22 = BitVec.ofNat 64 (tableShift level)) :
    ∃ after : Cursor start, RefreshedWord start a after kind level index := by
  have address : a.cpu.reg 9 + a.cpu.reg kind.window.index = start.source + BitVec.ofNat 64 index := by
    rw [source, atIndex]
  have readable : start.inputRegion.contains (start.source + BitVec.ofNat 64 index) 4 :=
    containsOffset (entry.regions start.inputRegion (by simp)) fits (by decide)
  obtain ⟨b, load, bPC, bWord, bKept, bMem⟩ := loadWindowTrace entry a kind.window pc (address.symm ▸ readable)
  have multiplierKept := bKept 27 (by decide) (by decide) (by cases kind <;> decide)
  have shiftKept := bKept 22 (by decide) (by decide) (by cases kind <;> decide)
  have ready : b.cpu.pc = start.code + BitVec.ofNat 64 kind.slot.offset := by rw [← kind.link.1]; exact bPC
  obtain ⟨after, hash, finalPC, finalHash, finalKept, finalMem⟩ := hashPairTrace entry b kind.slot level valid ready
    (multiplierKept.trans multiplier) (shiftKept.trans shift)
  have word : b.cpu.reg kind.window.result = (wordAt start index).zeroExtend 64 := by
    rw [bWord, address, windowSource entry a fits]
  rw [address] at load
  refine ⟨after, ⟨Path.append load hash, finalPC, ?_, ?_, ?_, finalMem.trans bMem, ?_⟩⟩
  · rw [finalHash, ← kind.link.2, word]
    simp
  · intro kept
    exact (finalKept _ kept).trans word
  · intro r p5 p6 pResult pOutput
    exact (finalKept r pOutput).trans (bKept r p5 p6 pResult)
  · intro past
    apply OwnsEvents.append (ownsWindow entry kind.window _ readable past)
    cases kind
    · exact ownsInstructions start.code [(642, 4), (646, 4)] _ _
    · exact ownsInstructions start.code [(696, 4), (700, 4)] _ _
    · exact ownsInstructions start.code [(800, 4), (804, 4)] _ _

inductive RefreshIndex where
  | prior
  | retry

def RefreshIndex.offset : RefreshIndex → Nat
  | .prior => 600
  | .retry => 758

def RefreshIndex.immediate : RefreshIndex → BitVec 12
  | .prior => -1
  | .retry => 1

def RefreshIndex.position (kind : RefreshIndex) (ending : Nat) : Nat :=
  match kind with
  | .prior => ending - 1
  | .retry => ending + 1

private def setIndex : RefreshIndex → Site
  | .prior => ⟨600, .base 0xfffc8893, .ITYPE (-1, .Regidx 25, .Regidx 17, .ADDI)⟩
  | .retry => ⟨758, .base 0x001c8893, .ITYPE (1, .Regidx 25, .Regidx 17, .ADDI)⟩

private theorem indexRow (kind : RefreshIndex) :
    siteAt (setIndex kind).offset = some (setIndex kind) ∧ (setIndex kind).offset = kind.offset ∧
    (setIndex kind).encoding.bytes.length = 4 ∧
    (setIndex kind).instruction = .ITYPE (kind.immediate, .Regidx 25, .Regidx 17, .ADDI) := by
  cases kind <;> exact ⟨rfl, rfl, rfl, rfl⟩

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

def refreshIndexTrace (code : Addr) (kind : RefreshIndex) : List Event :=
  [Snappy.ReadLength.RISCV64.site code kind.offset 4]

theorem refreshIndex {start : Call} (entry : Entry image start) (a : Cursor start)
    (kind : RefreshIndex) (ending : Nat) (positive : 0 < ending)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 kind.offset)
    (position : a.cpu.reg 25 = BitVec.ofNat 64 ending) :
    ∃ after : Cursor start, Path image start.code (refreshIndexTrace start.code kind) a.machine after.machine ∧
      after.cpu.pc = start.code + BitVec.ofNat 64 (kind.offset + 4) ∧
      after.cpu.reg 17 = BitVec.ofNat 64 (kind.position ending) ∧
      (∀ r, r ≠ 17 → after.cpu.reg r = a.cpu.reg r) ∧ after.memory = a.memory := by
  obtain ⟨row, off, width, op⟩ := indexRow kind
  have calculate : RegisterRetires a.machine (setIndex kind).encoding.bytes.length (setIndex kind).instruction
      ((a.cpu.put 17 (a.cpu.reg 25 + kind.immediate.signExtend 64)).advance 4) := by
    rw [width, op]
    apply retire_register_write _ _ a.registers
    exact run_ITYPE _ _ (a.registers.next (a.cpu.advance 4).pc) 17 25 kind.immediate .ADDI
  have atRow : a.cpu.pc = start.code + BitVec.ofNat 64 (setIndex kind).offset := by rwa [off]
  obtain ⟨after, ran, finalCPU, finalMem⟩ := a.regStep entry row atRow calculate
    (scope := scopeDataEmpty (by rw [op]; rfl))
  have event : observed a.cpu (setIndex kind) = Snappy.ReadLength.RISCV64.site start.code kind.offset 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc, width, op]
    rfl
  refine ⟨after, .next (event ▸ ran) (.done _), ?_, ?_, ?_, finalMem⟩
  · rw [finalCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]
    exact congrArg (start.code + ·) (BitVec.ofNat_add_ofNat kind.offset 4)
  · rw [finalCPU, reg_advance, reg_put]
    change a.cpu.reg 25 + kind.immediate.signExtend 64 = _
    rw [position]
    cases kind
    · change BitVec.ofNat 64 ending + (-1#64) = BitVec.ofNat 64 (ending - 1)
      have sum : BitVec.ofNat 64 (ending - 1) + BitVec.ofNat 64 1 = BitVec.ofNat 64 ending := by
        rw [BitVec.ofNat_add_ofNat, Nat.sub_add_cancel (by omega)]
      rw [← sum, BitVec.add_assoc, show (1#64 : Addr) + (-1#64) = 0#64 by decide, BitVec.add_zero]
    · exact BitVec.ofNat_add_ofNat _ _
  · intro r other
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [finalCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right other]

end Snappy.CompressBlock.RISCV64
