import SnappyProofs.FrameUncompress.ARM64TagDispatch

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (subtract_carry32 subtract_zero32)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem branchWordEqual (base : Addr) (s : State) (src : Reg) (value : BitVec 32) (delta : Addr) :
    let compared := compareWord s src value
    (program base).evalInst (.bCond .EQ delta) compared =
      compared.setPC (compared.pc + if s.readReg32 src = value then delta else 4#64) := by
  dsimp only
  have zero : (compareWord s src value).pstate.z = (s.readReg32 src == value) :=
    subtract_zero32 _ _
  by_cases same : s.readReg32 src = value <;>
    simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.advancePC, State.setPC, zero, same]

theorem branchWordAbove (base : Addr) (s : State) (src : Reg) (value : BitVec 32) (delta : Addr) :
    let compared := compareWord s src value
    (program base).evalInst (.bCond .HI delta) compared =
      compared.setPC (compared.pc + if value.toNat < (s.readReg32 src).toNat then delta else 4#64) := by
  dsimp only
  have carry : (compareWord s src value).pstate.c = decide (value.toNat ≤ (s.readReg32 src).toNat) :=
    subtract_carry32 _ _
  have zero : (compareWord s src value).pstate.z = (s.readReg32 src == value) :=
    subtract_zero32 _ _
  by_cases same : s.readReg32 src = value
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.advancePC, State.setPC, carry, zero, same]
  · have distinct : (s.readReg32 src).toNat ≠ value.toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
    by_cases above : value.toNat < (s.readReg32 src).toNat
    · have enough : value.toNat ≤ (s.readReg32 src).toNat := by omega
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, carry, zero, same, enough, above]
    · have smaller : ¬value.toNat ≤ (s.readReg32 src).toNat := by omega
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.advancePC, State.setPC, carry, smaller, above]

def bodyPointer (s : State) : State :=
  let aligned := (s.writeReg64 .x12 (s.readReg64 .x19 + s.readReg64 .x24)).advancePC
  (aligned.writeReg64 .x12 (aligned.readReg64 .x12 + 4#64)).advancePC

def identifierDispatch (base : Addr) (s : State) : State :=
  (compareWord s .x10 255#32).setPC
    (base + if s.readReg32 .x10 = 255#32 then 408#64 else 176#64)

def dataDispatch (base : Addr) (s : State) : State :=
  (compareWord s .x10 1#32).setPC
    (base + if 1 < (s.readReg32 .x10).toNat then 452#64 else 184#64)

def chunkDispatched (base : Addr) (s : State) : State :=
  let id := identifierDispatch base (bodyPointer s)
  if s.readReg32 .x10 = 255#32 then id else dataDispatch base id

theorem checkChunkType {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 160#64) :
    ∃ rows final, WrapperSteps base rows s final ∧ rows.length ≤ 6 ∧
      final.pc = base + (if s.readReg32 .x10 = 255#32 then 408#64 else
        if 1 < (s.readReg32 .x10).toNat then 452#64 else 184#64) ∧
      final.readReg64 .x12 = s.readReg64 .x19 + s.readReg64 .x24 + 4#64 ∧
      final.mem = s.mem ∧ final = chunkDispatched base s ∧
      rows.map (fun row => row.1.val) = (if s.readReg32 .x10 = 255#32 then [40, 41, 42, 43] else [40, 41, 42, 43, 44, 45]) := by
  let header := (s.writeReg64 .x12 (s.readReg64 .x19 + s.readReg64 .x24)).advancePC
  let body := bodyPointer s
  let compared := compareWord body .x10 255#32
  have pcA : header.pc = base + 164#64 := by
    simp [header, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have pcB : body.pc = base + 168#64 := by
    change header.pc + 4#64 = _
    rw [pcA, BitVec.add_assoc] <;> rfl
  have pcC : compared.pc = base + 172#64 := by
    simp [compared, compareWord, State.advancePC, State.setPState, pcB, BitVec.add_assoc]
  have tag : body.readReg32 .x10 = s.readReg32 .x10 := by
    simp [body, bodyPointer, State.advancePC, State.writeReg64, State.readReg32, State.readReg64, RegFile.read, RegFile.write]
  have first := WrapperSteps.one (s := s) ⟨40, by decide⟩ pc (by decide +kernel) image running
    (addRegister base s .x12 .x19 .x24)
  have second := WrapperSteps.one (s := header) ⟨41, by decide⟩ pcA (by decide +kernel) image running
    (addImmediate base header .x12 .x12 4)
  have third := WrapperSteps.one (s := body) ⟨42, by decide⟩ pcB (by decide +kernel) image running
    (compareWordImmediate base body .x10 255)
  have route : (program base).evalInst (.bCond .EQ 236) compared = identifierDispatch base body := by
    have branch := branchWordEqual base body .x10 255#32 236
    change (program base).evalInst (.bCond .EQ 236) compared =
      compared.setPC (compared.pc + if body.readReg32 .x10 = 255#32 then 236#64 else 4#64) at branch
    rw [branch, pcC]
    by_cases id : body.readReg32 .x10 = 255#32 <;> simp [identifierDispatch, compared, id, BitVec.add_assoc]
  have fourth := WrapperSteps.one (s := compared) ⟨43, by decide⟩ pcC (by decide +kernel) image running route
  have head := first.append (second.append (third.append fourth))
  let sorted := identifierDispatch base body
  have pointer : sorted.readReg64 .x12 = s.readReg64 .x19 + s.readReg64 .x24 + 4#64 := by
    simp [sorted, identifierDispatch, body, bodyPointer, compareWord, State.setPC, State.advancePC, State.setPState,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  by_cases id : s.readReg32 .x10 = 255#32
  · refine ⟨_, sorted, head, by change 4 ≤ 6; decide, ?_, pointer, rfl, ?_, ?_⟩
    · simp [sorted, identifierDispatch, tag, id, State.setPC]
    · simp [chunkDispatched, id, sorted, body]
    · rw [ite_eq_left id] <;> rfl
  · have pcD : sorted.pc = base + 176#64 := by simp [sorted, identifierDispatch, tag, id, State.setPC]
    have sortedTag : sorted.readReg32 .x10 = s.readReg32 .x10 := tag
    let tested := compareWord sorted .x10 1#32
    have pcE : tested.pc = base + 180#64 := by
      simp [tested, compareWord, State.advancePC, State.setPState, pcD, BitVec.add_assoc]
    have fifth := WrapperSteps.one (s := sorted) ⟨44, by decide⟩ pcD (by decide +kernel) image running
      (compareWordImmediate base sorted .x10 1)
    have next : (program base).evalInst (.bCond .HI 272) tested = dataDispatch base sorted := by
      have branch := branchWordAbove base sorted .x10 1#32 272
      change (program base).evalInst (.bCond .HI 272) tested =
        tested.setPC (tested.pc + if 1 < (sorted.readReg32 .x10).toNat then 272#64 else 4#64) at branch
      rw [branch, pcE]
      by_cases data : 1 < (sorted.readReg32 .x10).toNat <;> simp [dataDispatch, tested, data, BitVec.add_assoc]
    have sixth := WrapperSteps.one (s := tested) ⟨45, by decide⟩ pcE (by decide +kernel) image running next
    refine ⟨_, dataDispatch base sorted, head.append (fifth.append sixth), by change 6 ≤ 6; decide, ?_, pointer, rfl, ?_, ?_⟩
    · simp [dataDispatch, State.setPC, sortedTag, id]
    · simp [chunkDispatched, id, sorted, body]
    · rw [ite_eq_right id] <;> rfl

end Snappy.FrameUncompress.ARM64
