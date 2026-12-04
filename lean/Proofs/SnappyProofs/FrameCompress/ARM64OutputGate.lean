import SnappyProofs.FrameCompress.ARM64ScratchGate

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access subtract_word)
open Snappy.FrameCompressSize.ARM64 (model_add_result)

private theorem evalShift (base : Addr) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM .x9 .x9 16 63) s =
      assign s .x9 (s.readReg64 .x9 >>> 16) := by
  have field (old count : Addr) : evalBitfield .W64 .UBFM old count 16 63 = count >>> 16 := rfl
  simp [Program.evalInst, execInstWithSvc, execBitfield, field, assign, State.readReg, State.writeReg]

private theorem evalScaledAdd (base : Addr) (s : State) :
    (program base).evalInst (.addSubShift .W64 .ADD .x9 .x20 .x9 .LSL 3) s =
      assign s .x9 (s.readReg64 .x20 + (s.readReg64 .x9 <<< 3)) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, model_add_result, assign]

private theorem evalSubHeader (base : Addr) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUBS .x10 .x10 24 false) s =
      compare s .x10 .x10 24#64 := by
  simp [Program.evalInst, execInstWithSvc, compare, evalAddSub, State.readReg, State.writeReg]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem replay_output_gate_observed {base : Addr} {s : State}
    (image : Loaded base s.mem) (live : s.status = .Running) (pc : s.pc = base + 68#64)
    (readable : s.mem.canRead (s.readReg64 .x22) 8 = true) :
    ∃ final trace count, LocalPath base count trace s final ∧ count ≤ 10 ∧
      final.status = .Running ∧ final.mem = s.mem ∧ final.sp = s.sp ∧
      final.pc = (if (s.mem.read64 (s.readReg64 .x22)).toNat < 24 + (limitWord (s.readReg64 .x20)).toNat
        then smallBufferLabel base else base + 108#64) ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → final.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      trace = Schedule.output base (s.readReg64 .x22)
        (decide ((s.mem.read64 (s.readReg64 .x22)).toNat < 24)) := by
  let a := assign s .x9 65535
  let b := assign a .x9 (a.readReg64 .x20 + a.readReg64 .x9)
  let c := assign b .x9 (b.readReg64 .x9 >>> 16)
  let d := assign c .x9 (c.readReg64 .x20 + (c.readReg64 .x9 <<< 3))
  let e := assign d .x9 (d.readReg64 .x9 + 10#64)
  let f := assign e .x10 (e.mem.read64 (e.readReg64 .x22))
  let sub := compare f .x10 .x10 24#64
  have pcA : a.pc = base + 72#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have pcB : b.pc = base + 76#64 := by rw [assignPC, pcA, BitVec.add_assoc]; rfl
  have pcC : c.pc = base + 80#64 := by rw [assignPC, pcB, BitVec.add_assoc]; rfl
  have pcD : d.pc = base + 84#64 := by rw [assignPC, pcC, BitVec.add_assoc]; rfl
  have pcE : e.pc = base + 88#64 := by rw [assignPC, pcD, BitVec.add_assoc]; rfl
  have pcF : f.pc = base + 92#64 := by rw [assignPC, pcE, BitVec.add_assoc]; rfl
  have pcSub : sub.pc = base + 96#64 := by
    simp [sub, compare, State.advancePC, State.setPState, State.writeReg64, pcF, BitVec.add_assoc]
  have dst : e.readReg64 .x22 = s.readReg64 .x22 := by
    simp [e, d, c, b, a, assign, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  have readCap : e.mem.canRead (e.readReg64 (.gpr 22) + 0#64) 8 = true := by
    change s.mem.canRead (e.readReg64 .x22 + 0#64) 8 = true
    simpa only [dst, BitVec.add_zero] using readable
  have loadCap : (program base).evalInst (.ldr .W64 .X64 false .x10 (.Offset .x22 0)) e = f := by
    have actual := evalRead64 base e .x10 22 0#64 readCap
    change (program base).evalInst (.ldr .W64 .X64 false .x10 (.Offset .x22 0#64)) e =
      assign e .x10 (e.mem.read64 (e.readReg64 .x22 + 0#64)) at actual
    rw [BitVec.add_zero] at actual
    exact actual
  have step17 := LocalPath.one ⟨17, by decide⟩ pc (by decide +kernel) image live (evalMoveZero base s .x9 65535 0)
  have step18 := LocalPath.one ⟨18, by decide⟩ pcA (by decide +kernel) image live (evalAdd base a .x9 .x20 .x9)
  have step19 := LocalPath.one ⟨19, by decide⟩ pcB (by decide +kernel) image live (evalShift base b)
  have step20 := LocalPath.one ⟨20, by decide⟩ pcC (by decide +kernel) image live (evalScaledAdd base c)
  have step21 := LocalPath.one ⟨21, by decide⟩ pcD (by decide +kernel) image live (evalAddImmediate base d .x9 .x9 10)
  have step22 := LocalPath.one ⟨22, by decide⟩ pcE (by decide +kernel) image live loadCap
  have step23 := LocalPath.one ⟨23, by decide⟩ pcF (by decide +kernel) image live (evalSubHeader base f)
  let available := s.mem.read64 (s.readReg64 .x22)
  have fSize : f.readReg64 .x10 = available := by
    have accessible : e.mem.read64 (e.readReg64 .x22) = available := by
      rw [dst]
      rfl
    change (assign e .x10 (e.mem.read64 (e.readReg64 .x22))).readReg64 .x10 = _
    rw [accessible]
    simp [assign, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  have subLen : sub.readReg64 .x10 = available - 24#64 := by
    change (AddWithCarry64 (f.readReg64 .x10) (~~~24#64) true).1 = _
    rw [fSize]
    exact subtract_word _ _
  have expression : sub.readReg64 .x9 = limitWord (s.readReg64 .x20) := by
    simp [sub, compare, f, e, d, c, b, a, limitWord, assign, State.setPState, State.advancePC,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  have preserved (r : BitVec 5) (lo : r ≠ 9#5) (hi : r ≠ 10#5) :
      sub.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    change (assign f .x10 (AddWithCarry64 (f.readReg64 .x10) (~~~24#64) true).1).readReg64 (.gpr r) = _
    rw [assignOther _ _ hi]
    change (assign e .x10 _).readReg64 (.gpr r) = _
    rw [assignOther _ _ hi]
    exact (assignOther d _ lo).trans ((assignOther c _ lo).trans ((assignOther b _ lo).trans
      ((assignOther a _ lo).trans (assignOther s _ lo))))
  have tested := branchBelow base f .x10 .x10 24 96 352 448 100 pcSub (by decide) (by decide)
  change (program base).evalInst (.bCond .CC 352) sub =
    sub.setPC (if (f.readReg64 .x10).toNat < 24 then base + 448#64 else base + 100#64) at tested
  rw [fSize] at tested
  by_cases short : available.toNat < 24
  · rw [ite_eq_left short] at tested
    have step24 := LocalPath.one ⟨24, by decide⟩ pcSub (by decide +kernel) image live tested
    have early : available.toNat < 24 + (limitWord (s.readReg64 .x20)).toNat := by omega
    refine ⟨sub.setPC (base + 448#64), _, 8,
      step17.append (step18.append (step19.append (step20.append (step21.append
        (step22.append (step23.append step24)))))), by decide, live, rfl, rfl, ?_, preserved, ?_⟩
    change base + 448#64 = (if available.toNat < _ then _ else _)
    rw [ite_eq_left early]
    rfl
    · simp [Schedule.output, Schedule.fetch, Schedule.read, instructionAccess,
        Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, pc, pcA, pcB, pcC, pcD, pcE,
        pcF, pcSub, dst, short, available]
  · rw [ite_eq_right short] at tested
    let long := sub.setPC (base + 100#64)
    have step24 := LocalPath.one ⟨24, by decide⟩ pcSub (by decide +kernel) image live tested
    let compared := compare long .xzr .x10 (long.readReg64 .x9)
    have pcCmp : compared.pc = base + 104#64 := by
      simp [compared, long, compare, State.setPC, State.advancePC, State.setPState,
        State.writeReg64, BitVec.add_assoc]
    have step25 := LocalPath.one ⟨25, by decide⟩ (show long.pc = base + 100#64 from rfl)
      (by decide +kernel) image live (evalCompare base long .x10 .x9)
    let final := compared.setPC (if (long.readReg64 .x10).toNat < (long.readReg64 .x9).toNat
      then base + 448#64 else base + 108#64)
    have step26 := LocalPath.one ⟨26, by decide⟩ pcCmp (by decide +kernel) image live
      (branchBelow base long .x10 .xzr (long.readReg64 .x9) 104 344 448 108 pcCmp (by decide) (by decide))
    refine ⟨final, _, 10, step17.append (step18.append (step19.append (step20.append (step21.append
      (step22.append (step23.append (step24.append (step25.append step26)))))))), by decide, live, rfl, rfl, ?_, ?_, ?_⟩
    · change (if (sub.readReg64 .x10).toNat < (sub.readReg64 .x9).toNat then _ else _) =
        (if available.toNat < _ then _ else _)
      rw [subLen, expression, BitVec.toNat_sub_of_le (Nat.le_of_not_gt short)]
      have condition : available.toNat - 24 < (limitWord (s.readReg64 .x20)).toNat ↔
          available.toNat < 24 + (limitWord (s.readReg64 .x20)).toNat := by omega
      simp [condition, smallBufferLabel]
    · exact preserved
    · simp [Schedule.output, Schedule.fetch, Schedule.read, instructionAccess,
        Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, pc, pcA, pcB, pcC, pcD, pcE,
        pcF, pcSub, dst, pcCmp, short, available, long, State.setPC]


theorem replay_output_gate {base : Addr} {s : State}
    (image : Loaded base s.mem) (live : s.status = .Running) (pc : s.pc = base + 68#64)
    (readable : s.mem.canRead (s.readReg64 .x22) 8 = true) :
    ∃ final trace count, LocalPath base count trace s final ∧ count ≤ 10 ∧
      final.status = .Running ∧ final.mem = s.mem ∧ final.sp = s.sp ∧
      final.pc = (if (s.mem.read64 (s.readReg64 .x22)).toNat < 24 + (limitWord (s.readReg64 .x20)).toNat
        then smallBufferLabel base else base + 108#64) ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → final.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  obtain ⟨next, trace, count, path, ticks, running, mem, sp, finish, keep, _⟩ :=
    replay_output_gate_observed image live pc readable
  exact ⟨next, trace, count, path, ticks, running, mem, sp, finish, keep⟩

end Snappy.FrameCompress.ARM64
