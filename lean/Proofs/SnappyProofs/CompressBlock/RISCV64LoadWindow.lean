import SnappyProofs.CompressBlock.RISCV64Setup
import SnappyProofs.CompressBlock.RISCV64Trace

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.GetUncompressedLength.RISCV64 (containedAt)
open Snappy.ReadLength.RISCV64 (Event)

set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

inductive Window where
  | first
  | nextProbe
  | probe
  | candidate
  | refreshPrior
  | refreshCurrent
  | refreshCandidate
  | resume

def Window.offset : Window → Nat
  | .first => 98
  | .nextProbe => 180
  | .probe => 226
  | .candidate => 264
  | .refreshPrior => 604
  | .refreshCurrent => 658
  | .refreshCandidate => 716
  | .resume => 762

def Window.index : Window → Reg
  | .first => 25
  | .nextProbe => 14
  | .probe => 25
  | .candidate => 15
  | .refreshPrior => 17
  | .refreshCurrent => 25
  | .refreshCandidate => 15
  | .resume => 17

def Window.result : Window → Reg
  | .first => 7
  | .nextProbe => 7
  | .probe => 7
  | .candidate => 28
  | .refreshPrior => 7
  | .refreshCurrent => 31
  | .refreshCandidate => 28
  | .resume => 7

private def r : BitVec 5 → regidx := .Regidx

private def window0 : Window → Site
  | .first => ⟨98, .base 0x019482b3, .RTYPE (r 25, r 9, r 5, .ADD)⟩
  | .nextProbe => ⟨180, .base 0x00e482b3, .RTYPE (r 14, r 9, r 5, .ADD)⟩
  | .probe => ⟨226, .base 0x019482b3, .RTYPE (r 25, r 9, r 5, .ADD)⟩
  | .candidate => ⟨264, .base 0x00f482b3, .RTYPE (r 15, r 9, r 5, .ADD)⟩
  | .refreshPrior => ⟨604, .base 0x011482b3, .RTYPE (r 17, r 9, r 5, .ADD)⟩
  | .refreshCurrent => ⟨658, .base 0x019482b3, .RTYPE (r 25, r 9, r 5, .ADD)⟩
  | .refreshCandidate => ⟨716, .base 0x00f482b3, .RTYPE (r 15, r 9, r 5, .ADD)⟩
  | .resume => ⟨762, .base 0x011482b3, .RTYPE (r 17, r 9, r 5, .ADD)⟩

private def window1 : Window → Site
  | .first => ⟨102, .base 0x0002c383, .LOAD (0, r 5, r 7, true, 1)⟩
  | .nextProbe => ⟨184, .base 0x0002c383, .LOAD (0, r 5, r 7, true, 1)⟩
  | .probe => ⟨230, .base 0x0002c383, .LOAD (0, r 5, r 7, true, 1)⟩
  | .candidate => ⟨268, .base 0x0002ce03, .LOAD (0, r 5, r 28, true, 1)⟩
  | .refreshPrior => ⟨608, .base 0x0002c383, .LOAD (0, r 5, r 7, true, 1)⟩
  | .refreshCurrent => ⟨662, .base 0x0002cf83, .LOAD (0, r 5, r 31, true, 1)⟩
  | .refreshCandidate => ⟨720, .base 0x0002ce03, .LOAD (0, r 5, r 28, true, 1)⟩
  | .resume => ⟨766, .base 0x0002c383, .LOAD (0, r 5, r 7, true, 1)⟩

private def window2 : Window → Site
  | .first => ⟨106, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩
  | .nextProbe => ⟨188, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩
  | .probe => ⟨234, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩
  | .candidate => ⟨272, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩
  | .refreshPrior => ⟨612, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩
  | .refreshCurrent => ⟨666, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩
  | .refreshCandidate => ⟨724, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩
  | .resume => ⟨770, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩

private def window3 : Window → Site
  | .first => ⟨110, .compressed 0x0322, .C_SLLI (8, r 6)⟩
  | .nextProbe => ⟨192, .compressed 0x0322, .C_SLLI (8, r 6)⟩
  | .probe => ⟨238, .compressed 0x0322, .C_SLLI (8, r 6)⟩
  | .candidate => ⟨276, .compressed 0x0322, .C_SLLI (8, r 6)⟩
  | .refreshPrior => ⟨616, .compressed 0x0322, .C_SLLI (8, r 6)⟩
  | .refreshCurrent => ⟨670, .compressed 0x0322, .C_SLLI (8, r 6)⟩
  | .refreshCandidate => ⟨728, .compressed 0x0322, .C_SLLI (8, r 6)⟩
  | .resume => ⟨774, .compressed 0x0322, .C_SLLI (8, r 6)⟩

private def window4 : Window → Site
  | .first => ⟨112, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩
  | .nextProbe => ⟨194, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩
  | .probe => ⟨240, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩
  | .candidate => ⟨278, .base 0x006e6e33, .RTYPE (r 6, r 28, r 28, .OR)⟩
  | .refreshPrior => ⟨618, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩
  | .refreshCurrent => ⟨672, .base 0x006fefb3, .RTYPE (r 6, r 31, r 31, .OR)⟩
  | .refreshCandidate => ⟨730, .base 0x006e6e33, .RTYPE (r 6, r 28, r 28, .OR)⟩
  | .resume => ⟨776, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩

private def window5 : Window → Site
  | .first => ⟨116, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩
  | .nextProbe => ⟨198, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩
  | .probe => ⟨244, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩
  | .candidate => ⟨282, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩
  | .refreshPrior => ⟨622, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩
  | .refreshCurrent => ⟨676, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩
  | .refreshCandidate => ⟨734, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩
  | .resume => ⟨780, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩

private def window6 : Window → Site
  | .first => ⟨120, .compressed 0x0342, .C_SLLI (16, r 6)⟩
  | .nextProbe => ⟨202, .compressed 0x0342, .C_SLLI (16, r 6)⟩
  | .probe => ⟨248, .compressed 0x0342, .C_SLLI (16, r 6)⟩
  | .candidate => ⟨286, .compressed 0x0342, .C_SLLI (16, r 6)⟩
  | .refreshPrior => ⟨626, .compressed 0x0342, .C_SLLI (16, r 6)⟩
  | .refreshCurrent => ⟨680, .compressed 0x0342, .C_SLLI (16, r 6)⟩
  | .refreshCandidate => ⟨738, .compressed 0x0342, .C_SLLI (16, r 6)⟩
  | .resume => ⟨784, .compressed 0x0342, .C_SLLI (16, r 6)⟩

private def window7 : Window → Site
  | .first => ⟨122, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩
  | .nextProbe => ⟨204, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩
  | .probe => ⟨250, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩
  | .candidate => ⟨288, .base 0x006e6e33, .RTYPE (r 6, r 28, r 28, .OR)⟩
  | .refreshPrior => ⟨628, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩
  | .refreshCurrent => ⟨682, .base 0x006fefb3, .RTYPE (r 6, r 31, r 31, .OR)⟩
  | .refreshCandidate => ⟨740, .base 0x006e6e33, .RTYPE (r 6, r 28, r 28, .OR)⟩
  | .resume => ⟨786, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩

private def window8 : Window → Site
  | .first => ⟨126, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩
  | .nextProbe => ⟨208, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩
  | .probe => ⟨254, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩
  | .candidate => ⟨292, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩
  | .refreshPrior => ⟨632, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩
  | .refreshCurrent => ⟨686, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩
  | .refreshCandidate => ⟨744, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩
  | .resume => ⟨790, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩

private def window9 : Window → Site
  | .first => ⟨130, .compressed 0x0362, .C_SLLI (24, r 6)⟩
  | .nextProbe => ⟨212, .compressed 0x0362, .C_SLLI (24, r 6)⟩
  | .probe => ⟨258, .compressed 0x0362, .C_SLLI (24, r 6)⟩
  | .candidate => ⟨296, .compressed 0x0362, .C_SLLI (24, r 6)⟩
  | .refreshPrior => ⟨636, .compressed 0x0362, .C_SLLI (24, r 6)⟩
  | .refreshCurrent => ⟨690, .compressed 0x0362, .C_SLLI (24, r 6)⟩
  | .refreshCandidate => ⟨748, .compressed 0x0362, .C_SLLI (24, r 6)⟩
  | .resume => ⟨794, .compressed 0x0362, .C_SLLI (24, r 6)⟩

private def window10 : Window → Site
  | .first => ⟨132, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩
  | .nextProbe => ⟨214, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩
  | .probe => ⟨260, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩
  | .candidate => ⟨298, .base 0x006e6e33, .RTYPE (r 6, r 28, r 28, .OR)⟩
  | .refreshPrior => ⟨638, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩
  | .refreshCurrent => ⟨692, .base 0x006fefb3, .RTYPE (r 6, r 31, r 31, .OR)⟩
  | .refreshCandidate => ⟨750, .base 0x006e6e33, .RTYPE (r 6, r 28, r 28, .OR)⟩
  | .resume => ⟨796, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩

private structure Reviewed (site : Site) (offset width : Nat) (instruction : instruction) : Prop where
  loaded : siteAt site.offset = some site
  offset : site.offset = offset
  width : site.encoding.bytes.length = width
  decoded : site.instruction = instruction

private theorem addRow (w : Window) :
    Reviewed (window0 w) w.offset 4 (.RTYPE (.Regidx w.index, .Regidx 9, .Regidx 5, .ADD)) := by
  cases w <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem firstRow (w : Window) :
    Reviewed (window1 w) (w.offset + 4) 4 (.LOAD (0, .Regidx 5, .Regidx w.result, true, 1)) := by
  cases w <;> exact ⟨rfl, rfl, rfl, rfl⟩

inductive Lane where
  | second
  | third
  | fourth

private def Lane.index : Lane → Nat
  | .second => 1
  | .third => 2
  | .fourth => 3

private def Lane.start : Lane → Nat
  | .second => 8
  | .third => 18
  | .fourth => 28

private def Lane.load : Lane → Window → Site
  | .second => window2
  | .third => window5
  | .fourth => window8

private def Lane.shift : Lane → Window → Site
  | .second => window3
  | .third => window6
  | .fourth => window9

private def Lane.combine : Lane → Window → Site
  | .second => window4
  | .third => window7
  | .fourth => window10

private theorem Lane.loadRow (lane : Lane) (w : Window) :
    Reviewed (lane.load w) (w.offset + lane.start) 4
      (.LOAD (BitVec.ofNat 12 lane.index, .Regidx 5, .Regidx 6, true, 1)) := by
  cases lane <;> cases w <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem Lane.shiftRow (lane : Lane) (w : Window) :
    Reviewed (lane.shift w) (w.offset + lane.start + 4) 2
      (.C_SLLI (BitVec.ofNat 6 (8 * lane.index), .Regidx 6)) := by
  cases lane <;> cases w <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem Lane.combineRow (lane : Lane) (w : Window) :
    Reviewed (lane.combine w) (w.offset + lane.start + 6) 4
      (.RTYPE (.Regidx 6, .Regidx w.result, .Regidx w.result, .OR)) := by
  cases lane <;> cases w <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem Lane.imm (lane : Lane) :
    (BitVec.ofNat 12 lane.index).signExtend 64 = BitVec.ofNat 64 lane.index := by
  cases lane <;> decide

private theorem Lane.shiftValue (lane : Lane) : (BitVec.ofNat 6 (8 * lane.index)).toNat = 8 * lane.index := by
  cases lane <;> decide

private theorem Window.notScratch (w : Window) : w.result ≠ 5 ∧ w.result ≠ 6 ∧ w.result ≠ 0 := by
  cases w <;> decide

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

private theorem pcAdded (base : Addr) (left right : Nat) :
    base + BitVec.ofNat 64 left + BitVec.ofNat 64 right = base + BitVec.ofNat 64 (left + right) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem pcStep {s t : CPU} {dst : Reg} {value base : Addr} {offset width : Nat}
    (step : t = (s.put dst value).advance width) (pc : s.pc = base + BitVec.ofNat 64 offset) :
    t.pc = base + BitVec.ofNat 64 (offset + width) := by
  rw [step, CPU.advance, pc_put, pc, pcAdded]

private theorem regWritten {s t : CPU} {dst : Reg} {value : Addr} {width : Nat}
    (step : t = (s.put dst value).advance width) (nonzero : dst ≠ 0) : t.reg dst = value := by
  rw [step, reg_advance, reg_put, ite_eq_right nonzero, ite_eq_left rfl]

private theorem regKept {s t : CPU} {dst r : Reg} {value : Addr} {width : Nat}
    (step : t = (s.put dst value).advance width) (other : r ≠ dst) : t.reg r = s.reg r := by
  by_cases zero : r = (0 : Reg)
  · subst r; rw [reg_zero, reg_zero]
  · rw [step, reg_advance, reg_put, ite_eq_right zero, ite_eq_right other]

private theorem wordLane {start : Call} (entry : Entry image start) {address : Addr} {i : Nat}
    (owned : start.inputRegion.contains address 4) (inside : i < 4) :
    Readable start (address + BitVec.ofNat 64 i) 1 :=
  .inl (.inr (.inl (containedAt (entry.regions start.inputRegion (by simp)) owned inside).2))

private def laneValue (memory : Memory) (address : Addr) (lane : Lane) : Addr :=
  (memory.read8 (address + BitVec.ofNat 64 lane.index)).zeroExtend 64 <<< (8 * lane.index)

private def laneTrace (code : Addr) (w : Window) (lane : Lane) (address : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site code (w.offset + lane.start) 4
      [⟨.read, address + BitVec.ofNat 64 lane.index, 1⟩],
   Snappy.ReadLength.RISCV64.site code (w.offset + lane.start + 4) 2,
   Snappy.ReadLength.RISCV64.site code (w.offset + lane.start + 6) 4]

def windowTrace (code : Addr) (w : Window) (address : Addr) : List Event :=
  Snappy.ReadLength.RISCV64.site code w.offset 4 ::
    Snappy.ReadLength.RISCV64.site code (w.offset + 4) 4 [⟨.read, address, 1⟩] ::
    (laneTrace code w .second address ++ laneTrace code w .third address ++ laneTrace code w .fourth address)

private theorem runLane {start : Call} (entry : Entry image start) (a : Cursor start)
    (w : Window) (lane : Lane) (pc : a.cpu.pc = start.code + BitVec.ofNat 64 (w.offset + lane.start))
    (owned : start.inputRegion.contains (a.cpu.reg 5) 4) :
    ∃ after : Cursor start, Path image start.code (laneTrace start.code w lane (a.cpu.reg 5)) a.machine after.machine ∧
      after.cpu.pc = start.code + BitVec.ofNat 64 (w.offset + lane.start + 10) ∧
      after.cpu.reg w.result = a.cpu.reg w.result ||| laneValue a.memory (a.cpu.reg 5) lane ∧
      (∀ r, r ≠ 6 → r ≠ w.result → after.cpu.reg r = a.cpu.reg r) ∧
      after.memory = a.memory := by
  let first := lane.load w
  let shift := lane.shift w
  let combine := lane.combine w
  have row0 := lane.loadRow w
  have row1 := lane.shiftRow w
  have row2 := lane.combineRow w
  have loadPC : a.cpu.pc = start.code + BitVec.ofNat 64 first.offset := by rw [row0.offset]; exact pc
  have permission : Readable start (a.cpu.reg 5 + (BitVec.ofNat 12 lane.index).signExtend 64) 1 := by
    rw [lane.imm]
    exact wordLane entry owned (by cases lane <;> decide)
  obtain ⟨b, p0, bCPU, bMem⟩ := a.load8 entry (site := first) row0.loaded loadPC 5 6
    (BitVec.ofNat 12 lane.index) ⟨row0.width, row0.decoded⟩ permission
  have shiftPC : b.cpu.pc = start.code + BitVec.ofNat 64 shift.offset := by
    rw [row1.offset]
    exact pcStep bCPU pc
  have shiftAction : RegisterRetires b.machine shift.encoding.bytes.length shift.instruction
      ((b.cpu.put 6 (b.cpu.reg 6 <<< (BitVec.ofNat 6 (8 * lane.index)).toNat)).advance 2) := by
    rw [row1.width, row1.decoded]
    exact retire_C_SLLI_exact _ _ b.registers 6 _
  obtain ⟨c, p1, cCPU, cMem⟩ := b.regStep entry row1.loaded shiftPC shiftAction
    (scope := scopeDataEmpty (by rw [row1.decoded]; rfl))
  have combinePC : c.cpu.pc = start.code + BitVec.ofNat 64 combine.offset := by
    rw [row2.offset]
    have location := pcStep cCPU (pcStep bCPU pc)
    simpa only [show w.offset + lane.start + 4 + 2 = w.offset + lane.start + 6 by omega] using location
  have combineAction : RegisterRetires c.machine combine.encoding.bytes.length combine.instruction
      ((c.cpu.put w.result (c.cpu.reg w.result ||| c.cpu.reg 6)).advance 4) := by
    rw [row2.width, row2.decoded]
    apply retire_register_write _ _ c.registers
    exact run_RTYPE _ _ (c.registers.next (c.cpu.advance 4).pc) w.result w.result 6 .OR
  obtain ⟨after, p2, finalCPU, finalMem⟩ := c.regStep entry row2.loaded combinePC combineAction
    (scope := scopeDataEmpty (by rw [row2.decoded]; rfl))
  have ev0 : observed a.cpu first = Snappy.ReadLength.RISCV64.site start.code (w.offset + lane.start) 4
      [⟨.read, a.cpu.reg 5 + BitVec.ofNat 64 lane.index, 1⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [row0.width, row0.decoded, pc]
    change Snappy.ReadLength.RISCV64.instructionFetch (start.code + BitVec.ofNat 64 (w.offset + lane.start)) 4 ++
      [⟨.read, a.cpu.reg 5 + (BitVec.ofNat 12 lane.index).signExtend 64, 1⟩] = _
    rw [lane.imm]
  have ev1 : observed b.cpu shift =
      Snappy.ReadLength.RISCV64.site start.code (w.offset + lane.start + 4) 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [row1.width, row1.decoded, shiftPC, row1.offset]
    rfl
  have ev2 : observed c.cpu combine =
      Snappy.ReadLength.RISCV64.site start.code (w.offset + lane.start + 6) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [row2.width, row2.decoded, combinePC, row2.offset]
    rfl
  refine ⟨after, .next (ev0 ▸ p0) (.next (ev1 ▸ p1) (.next (ev2 ▸ p2) (.done _))),
    ?_, ?_, ?_, finalMem.trans (cMem.trans bMem)⟩
  · have startAt := pcStep cCPU (pcStep bCPU pc)
    have location := pcStep finalCPU startAt
    simpa only [show w.offset + lane.start + 4 + 2 + 4 = w.offset + lane.start + 10 by omega] using location
  · rw [regWritten finalCPU w.notScratch.2.2,
      regKept cCPU w.notScratch.2.1, regKept bCPU w.notScratch.2.1,
      regWritten cCPU (by decide), regWritten bCPU (by decide), lane.imm, lane.shiftValue]
    rfl
  · intro r notTemp notResult
    rw [regKept finalCPU notResult, regKept cCPU notTemp, regKept bCPU notTemp]

def windowValue (memory : Memory) (address : Addr) : Addr :=
  ((memory.read8 address).zeroExtend 64 ||| laneValue memory address .second) |||
      laneValue memory address .third ||| laneValue memory address .fourth

set_option linter.unusedSimpArgs false in
private theorem assembleWindow (low second third high : BitVec 8) :
    ((low.zeroExtend 64 ||| (second.zeroExtend 64 <<< 8)) ||| (third.zeroExtend 64 <<< 16)) |||
      (high.zeroExtend 64 <<< 24) = (((high ++ third) ++ second) ++ low).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, bound, decide_true, Bool.true_and]
  by_cases first : i < 8 <;> by_cases secondBit : i < 16 <;>
    by_cases thirdBit : i < 24 <;> by_cases within : i < 32 <;> try omega
  all_goals
    have cut8 : i - 8 < 8 ↔ i < 16 := by omega
    have cut16 : i - 16 < 8 ↔ i < 24 := by omega
    have low8 : Nat.blt (i - 8) 64 = true := by rw [Nat.blt_eq]; omega
    have low16 : Nat.blt (i - 16) 64 = true := by rw [Nat.blt_eq]; omega
    have low24 : Nat.blt (i - 24) 64 = true := by rw [Nat.blt_eq]; omega
    simp (discharger := omega) [first, secondBit, thirdBit, within, cut8, cut16, low8, low16, low24,
      Nat.sub_sub, BitVec.getLsbD_of_ge]
  all_goals omega

theorem windowValue_read32 (memory : Memory) (address : Addr) :
    windowValue memory address = (memory.read32 address).zeroExtend 64 := by
  simpa [windowValue, laneValue, Lane.index, Arm64.Memory.read32, BitVec.add_assoc] using
    assembleWindow (memory.read8 address) (memory.read8 (address + 1#64))
      (memory.read8 (address + 2#64)) (memory.read8 (address + 3#64))

theorem loadWindowTrace {start : Call} (entry : Entry image start) (a : Cursor start) (w : Window)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 w.offset)
    (input : start.inputRegion.contains (a.cpu.reg 9 + a.cpu.reg w.index) 4) :
    ∃ after : Cursor start, Path image start.code
        (windowTrace start.code w (a.cpu.reg 9 + a.cpu.reg w.index)) a.machine after.machine ∧
      after.cpu.pc = start.code + BitVec.ofNat 64 (w.offset + 38) ∧
      after.cpu.reg w.result = windowValue a.memory (a.cpu.reg 9 + a.cpu.reg w.index) ∧
      (∀ r, r ≠ 5 → r ≠ 6 → r ≠ w.result → after.cpu.reg r = a.cpu.reg r) ∧
      after.memory = a.memory := by
  let address := a.cpu.reg 9 + a.cpu.reg w.index
  have row0 := addRow w
  have row1 := firstRow w
  have add : RegisterRetires a.machine (window0 w).encoding.bytes.length (window0 w).instruction
      ((a.cpu.put 5 address).advance 4) := by
    rw [row0.width, row0.decoded]
    apply retire_register_write _ _ a.registers
    exact run_RTYPE _ _ (a.registers.next (a.cpu.advance 4).pc) 5 9 w.index .ADD
  have addPC : a.cpu.pc = start.code + BitVec.ofNat 64 (window0 w).offset := by rw [row0.offset]; exact pc
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry row0.loaded addPC add
    (scope := scopeDataEmpty (by rw [row0.decoded]; rfl))
  have firstPC : b.cpu.pc = start.code + BitVec.ofNat 64 (window1 w).offset := by rw [row1.offset]; exact pcStep bCPU pc
  have bAddr : b.cpu.reg 5 + (0 : BitVec 12).signExtend 64 = address := by
    rw [regWritten bCPU (by decide), show (0 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
  have grant : Readable start (b.cpu.reg 5 + (0 : BitVec 12).signExtend 64) 1 := by
    rw [bAddr]
    have reads := wordLane entry input (i := 0) (by decide)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, address] using reads
  obtain ⟨c, p1, cCPU, cMem⟩ :=
    b.load8 entry row1.loaded firstPC 5 w.result 0 ⟨row1.width, row1.decoded⟩ grant
  have pc2 : c.cpu.pc = start.code + BitVec.ofNat 64 (w.offset + Lane.second.start) := by
    have location := pcStep cCPU (pcStep bCPU pc)
    change c.cpu.pc = start.code + BitVec.ofNat 64 (w.offset + 8)
    simpa only [show w.offset + 4 + 4 = w.offset + 8 by omega] using location
  have cAddr : c.cpu.reg 5 = address := by
    rw [regKept cCPU w.notScratch.1.symm, regWritten bCPU (by decide)]
  have cWord : c.cpu.reg w.result = (a.memory.read8 address).zeroExtend 64 := by
    rw [regWritten cCPU w.notScratch.2.2, bAddr, bMem]
  obtain ⟨d, ran2, pc3, bits2, keeps2, mem2⟩ := runLane entry c w .second pc2 (cAddr.symm ▸ input)
  have dAddr := (keeps2 5 (by decide) w.notScratch.1.symm).trans cAddr
  obtain ⟨e, ran3, pc4, bits3, keeps3, mem3⟩ := runLane entry d w .third pc3 (dAddr.symm ▸ input)
  have eAddr := (keeps3 5 (by decide) w.notScratch.1.symm).trans dAddr
  obtain ⟨after, ran4, endPC, bits4, keeps4, mem4⟩ := runLane entry e w .fourth pc4 (eAddr.symm ▸ input)
  have ev0 : observed a.cpu (window0 w) = Snappy.ReadLength.RISCV64.site start.code w.offset 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc, row0.width, row0.decoded]
    rfl
  have ev1 : observed b.cpu (window1 w) = Snappy.ReadLength.RISCV64.site start.code (w.offset + 4) 4
      [⟨.read, address, 1⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [firstPC, row1.offset, row1.width, row1.decoded]
    change Snappy.ReadLength.RISCV64.instructionFetch (start.code + BitVec.ofNat 64 (w.offset + 4)) 4 ++
      [⟨.read, b.cpu.reg 5 + (0 : BitVec 12).signExtend 64, 1⟩] = _
    rw [bAddr]
  rw [cAddr] at ran2
  rw [dAddr] at ran3
  rw [eAddr] at ran4
  have lanes := Path.append ran2 (Path.append ran3 ran4)
  rw [← List.append_assoc] at lanes
  refine ⟨after, .next (ev0 ▸ p0) (.next (ev1 ▸ p1) lanes), endPC, ?_, ?_, ?_⟩
  · rw [bits4, bits3, bits2, cWord, eAddr, dAddr, cAddr, mem3, mem2, cMem, bMem]
    rfl
  · intro r notAddr notTemp notResult
    rw [keeps4 r notTemp notResult, keeps3 r notTemp notResult, keeps2 r notTemp notResult,
      regKept cCPU notResult, regKept bCPU notAddr]
  · exact mem4.trans (mem3.trans (mem2.trans (cMem.trans bMem)))

theorem loadWindow {start : Call} (entry : Entry image start) (a : Cursor start) (w : Window)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 w.offset)
    (input : start.inputRegion.contains (a.cpu.reg 9 + a.cpu.reg w.index) 4) :
    ∃ after : Cursor start, ∃ events, Path image start.code events a.machine after.machine ∧ events.length = 11 ∧
      after.cpu.pc = start.code + BitVec.ofNat 64 (w.offset + 38) ∧
      after.cpu.reg w.result = windowValue a.memory (a.cpu.reg 9 + a.cpu.reg w.index) ∧
      (∀ r, r ≠ 5 → r ≠ 6 → r ≠ w.result → after.cpu.reg r = a.cpu.reg r) ∧
      after.memory = a.memory := by
  obtain ⟨after, ran, finalPC, value, keep, memory⟩ := loadWindowTrace entry a w pc input
  exact ⟨after, _, ran, rfl, finalPC, value, keep, memory⟩

/-- Every data read in a four-byte window is borrowed from the source grant. -/
theorem ownsWindow {start : Call} (entry : Entry image start) (w : Window) (address : Addr)
    (within : start.inputRegion.contains address 4) (past : List Event) :
    Snappy.UncompressBlock.RISCV64.OwnsEvents (fun a => Borrowed start a 1) past
      (windowTrace start.code w address) := by
  apply Snappy.UncompressBlock.RISCV64.OwnsEvents.noWritesNeeded
  have valid := entry.regions start.inputRegion (by simp)
  have owned (i : Nat) (fit : i < 4) : Borrowed start (address + BitVec.ofNat 64 i) 1 :=
    .inr (.inl (containedAt valid within fit).2)
  intro event member op listed read lane fit
  simp only [windowTrace, laneTrace, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have access := read_in_data listed read
    simp only [List.mem_singleton, List.not_mem_nil] at access
  all_goals
    subst op
    have laneZero : lane = 0 := by change lane < 1 at fit; omega
    subst lane
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero]
    first
    | simpa using owned 0 (by decide)
    | exact owned 1 (by decide)
    | exact owned 2 (by decide)
    | exact owned 3 (by decide)

end Snappy.CompressBlock.RISCV64
