import SnappyProofs.FrameUncompress.ARM64Capacity

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.FrameCompressSize.ARM64 (model_add_result)
open Snappy.UncompressBlock.ARM64 (subtract_carry subtract_word)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem addImmediate (base : Addr) (s : State) (dst src : Reg) (immediate : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD dst src immediate false) s =
      (s.writeReg64 dst (s.readReg64 src + immediate.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg, State.readReg64, model_add_result]

theorem moveImmediate (base : Addr) (s : State) (dst : Reg) (immediate : BitVec 16) :
    (program base).evalInst (.moveWide .W64 .MOVZ dst immediate 0) s =
      (s.writeReg64 dst (immediate.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg]

def outputStart (s : State) : State := (s.writeReg64 .x27 (s.readReg64 .x22 + 24#64)).advancePC
def inputCursor (s : State) : State := (s.writeReg64 .x24 0).advancePC
def outputCursor (s : State) : State := (s.writeReg64 .x25 0).advancePC
def firstChunk (s : State) : State := (s.writeReg64 .x26 1).advancePC
def loopStart (s : State) : State := firstChunk (outputCursor (inputCursor (outputStart s)))

theorem startLoop {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 72#64) :
    ∃ rows, WrapperSteps base rows s (loopStart s) ∧ rows.length = 4 ∧ (loopStart s).pc = base + 88#64 ∧
      rows.map (fun row => row.1.val) = [18, 19, 20, 21] := by
  let a := outputStart s
  let b := inputCursor a
  let c := outputCursor b
  have pcA : a.pc = base + 76#64 := by simp [a, outputStart, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have pcB : b.pc = base + 80#64 := by simp [b, inputCursor, State.advancePC, State.writeReg64, pcA, BitVec.add_assoc]
  have pcC : c.pc = base + 84#64 := by simp [c, outputCursor, State.advancePC, State.writeReg64, pcB, BitVec.add_assoc]
  have first := WrapperSteps.one (s := s) ⟨18, by decide⟩ pc (by decide +kernel) image running
    (addImmediate base s .x27 .x22 24)
  have second := WrapperSteps.one (s := a) ⟨19, by decide⟩ pcA (by decide +kernel) image running
    (moveImmediate base a .x24 0)
  have third := WrapperSteps.one (s := b) ⟨20, by decide⟩ pcB (by decide +kernel) image running
    (moveImmediate base b .x25 0)
  have fourth := WrapperSteps.one (s := c) ⟨21, by decide⟩ pcC (by decide +kernel) image running
    (moveImmediate base c .x26 1)
  refine ⟨_, first.append (second.append (third.append fourth)), rfl, ?_, rfl⟩
  change (firstChunk c).pc = _
  simp [firstChunk, State.advancePC, State.writeReg64, pcC, BitVec.add_assoc]

theorem branchAtLeast (base : Addr) (s : State) (dst src : Reg) (value delta : Addr) :
    let compared := subtractFlags s dst src value
    (program base).evalInst (.bCond .CS delta) compared =
      compared.setPC (compared.pc + if value.toNat ≤ (s.readReg64 src).toNat then delta else 4#64) := by
  dsimp only
  have carry : (subtractFlags s dst src value).pstate.c =
      decide (value.toNat ≤ (s.readReg64 src).toNat) :=
    subtract_carry _ _
  by_cases enough : value.toNat ≤ (s.readReg64 src).toNat <;>
    simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.advancePC, State.setPC, carry, enough]

def demandTest (base : Addr) (s : State) : State :=
  (subtractFlags s .xzr .x25 (s.readReg64 .x21)).setPC
    (base + if (s.readReg64 .x21).toNat ≤ (s.readReg64 .x25).toNat then 468#64 else 96#64)

theorem checkDemand {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 88#64) :
    ∃ rows, WrapperSteps base rows s (demandTest base s) ∧ rows.length = 2 ∧
      rows.map (fun row => row.1.val) = [22, 23] := by
  let compared := subtractFlags s .xzr .x25 (s.readReg64 .x21)
  have nextPC : compared.pc = base + 92#64 := by
    simp [compared, subtractFlags, State.advancePC, State.writeReg64, State.setPState, pc, BitVec.add_assoc]
  have cmp := WrapperSteps.one (s := s) ⟨22, by decide⟩ pc (by decide +kernel) image running
    (subtractRegisters base s .xzr .x25 .x21)
  have effect : (program base).evalInst (.bCond .CS 376) compared = demandTest base s := by
    have resolved := branchAtLeast base s .xzr .x25 (s.readReg64 .x21) 376
    change (program base).evalInst (.bCond .CS 376) compared = _ at resolved
    rw [resolved]
    by_cases enough : (s.readReg64 .x21).toNat ≤ (s.readReg64 .x25).toNat <;>
      simp [demandTest, compared, nextPC, enough, BitVec.add_assoc]
  have branch := WrapperSteps.one (s := compared) ⟨23, by decide⟩ nextPC (by decide +kernel) image running effect
  exact ⟨_, cmp.append branch, rfl, rfl⟩

theorem subtractRegister (base : Addr) (s : State) (dst first second : Reg) :
    (program base).evalInst (.addSubShift .W64 .SUB dst first second .LSL 0) s =
      (s.writeReg64 dst (s.readReg64 first - s.readReg64 second)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, subtract_word]

def remainingInput (s : State) : State :=
  (s.writeReg64 .x9 (s.readReg64 .x20 - s.readReg64 .x24)).advancePC

def headerRoomTest (base : Addr) (s : State) : State :=
  let remaining := remainingInput s
  (subtractFlags remaining .xzr .x9 4).setPC
    (base + if (s.readReg64 .x20).toNat - (s.readReg64 .x24).toNat < 4 then 536#64 else 108#64)

theorem checkHeaderRoom {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 96#64) (position : (s.readReg64 .x24).toNat ≤ (s.readReg64 .x20).toNat) :
    ∃ rows, WrapperSteps base rows s (headerRoomTest base s) ∧ rows.length = 3 ∧
      rows.map (fun row => row.1.val) = [24, 25, 26] := by
  let remaining := remainingInput s
  let compared := subtractFlags remaining .xzr .x9 4#64
  have nextPC : remaining.pc = base + 100#64 := by
    simp [remaining, remainingInput, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have branchPC : compared.pc = base + 104#64 := by
    simp [compared, subtractFlags, State.advancePC, State.writeReg64, State.setPState, nextPC, BitVec.add_assoc]
  have available : (remaining.readReg64 .x9).toNat = (s.readReg64 .x20).toNat - (s.readReg64 .x24).toNat := by
    simp only [remaining, remainingInput, State.advancePC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    exact BitVec.toNat_sub_of_le position
  have diff := WrapperSteps.one (s := s) ⟨24, by decide⟩ pc (by decide +kernel) image running
    (subtractRegister base s .x9 .x20 .x24)
  have cmp := WrapperSteps.one (s := remaining) ⟨25, by decide⟩ nextPC (by decide +kernel) image running
    (subtractImmediate base remaining .xzr .x9 4)
  have effect : (program base).evalInst (.bCond .CC 432) compared = headerRoomTest base s := by
    have resolved := branchBelow base remaining .xzr .x9 4#64 432
    change (program base).evalInst (.bCond .CC 432) compared =
      compared.setPC (compared.pc + if (remaining.readReg64 .x9).toNat < 4 then 432#64 else 4#64) at resolved
    rw [resolved, branchPC, available]
    by_cases enough : (s.readReg64 .x20).toNat - (s.readReg64 .x24).toNat < 4 <;>
      simp [headerRoomTest, compared, remaining, enough, BitVec.add_assoc]
  have branch := WrapperSteps.one (s := compared) ⟨26, by decide⟩ branchPC (by decide +kernel) image running effect
  exact ⟨_, diff.append (cmp.append branch), rfl, rfl⟩

end Snappy.FrameUncompress.ARM64
