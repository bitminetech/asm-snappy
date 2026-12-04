import SnappyProofs.FrameCompress.ARM64Counted
import SnappyProofs.CompressBlock.ARM64Replay

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)
open Snappy.CompressBlock.ARM64 (MemRefines runLdr runStr runLdp runStp)

private theorem read_reg (s : State) (m : Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := by cases r <;> rfl

private theorem read_width (s : State) (m : Memory) (w : Width) (r : Reg) :
    (s.setMem m).readReg w r = s.readReg w r := by
  cases w <;> simp [State.readReg, State.readReg32, read_reg]

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
private theorem eval_replay {base : Addr} {s : State} {full : Memory} {op : Instr}
    (sub : MemRefines s.mem full) (allowed : boundedOp op = true)
    (success : ((program base).evalInst op s).status = .Running) :
    ∃ nextFull, (program base).evalInst op (s.setMem full) =
      ((program base).evalInst op s).setMem nextFull ∧
      MemRefines ((program base).evalInst op s).mem nextFull := by
  cases op <;> try contradiction
  case ldr w width signed r mode => exact ⟨full, runLdr sub w width signed r mode success⟩
  case str width r mode => exact runStr sub width r mode success
  case ldp w signed r r' mode => exact ⟨full, runLdp sub w signed r r' mode success⟩
  case stp w r r' mode => exact runStp sub w r r' mode success
  all_goals
    simp only [Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
      execLogicalImm, execLogicalShift, execMoveWide, execBitfield, execDataProc2, execDataProc3, execCondSelect,
      read_reg, read_width, show (s.setMem full).pstate = s.pstate by rfl]
    first
    | exact ⟨full, rfl, sub⟩
    | (split <;> first | exact ⟨full, rfl, sub⟩ | (split <;> exact ⟨full, rfl, sub⟩))

private theorem access_setMem (s : State) (m : Memory) (op : Instr) :
    instructionAccess (s.setMem m) op = instructionAccess s op := by
  have same (mode : AddrMode) : evalAddrMode (s.setMem m) mode = evalAddrMode s mode := by
    cases mode <;> rfl
  cases op <;> simp only [instructionAccess, Snappy.UncompressBlock.ARM64.instructionAccess,
    same, show (s.setMem m).pc = s.pc from rfl]

private theorem fetch_replay {base : Addr} {s : State} {full : Memory} {op : Instr}
    (sub : MemRefines s.mem full) (fetched : (program base).fetchMem s.mem s.pc = some op) :
    (program base).fetchMem full s.pc = some op := by
  have rule (m : Memory) : (program base).fetchMem m s.pc =
      (if s.pc.toNat % 4 ≠ 0 then none else if !m.canExec s.pc 4 then none else decode (m.read32 s.pc)) := rfl
  rw [rule] at fetched ⊢
  split at fetched
  · contradiction
  · next aligned =>
    rw [ite_eq_right aligned]
    split at fetched
    · contradiction
    · next executable =>
      have granted : s.mem.canExec s.pc 4 = true := by cases h : s.mem.canExec s.pc 4 <;> simp_all
      simp [sub.canExec granted, ← sub.readOpcode granted, fetched]

theorem Counted.entry_running {base : Addr} {inside : Addr → Prop} {n : Nat} {trace : List Access}
    {s t : State} (path : Counted base inside s t n trace) (finished : t.status = .Running) :
    s.status = .Running := by
  cases path with
  | done => exact finished
  | more _ first _ _ => exact first.instruction.choose_spec.1

theorem Counted.replay {base : Addr} {inside : Addr → Prop} {n : Nat} {trace : List Access}
    {s t : State} (path : Counted base inside s t n trace) (finished : t.status = .Running)
    {full : Memory} (sub : MemRefines s.mem full) :
    ∃ memory, MemRefines t.mem memory ∧ Counted base inside (s.setMem full) (t.setMem memory) n trace := by
  induction path generalizing full with
  | done => exact ⟨full, sub, .done⟩
  | @more before mid after first count rest code retirement allowed tail ih =>
    obtain ⟨op, running, fetch, eval, traceEq⟩ := retirement
    have success : ((program base).evalInst op before).status = .Running := by
      rw [eval]
      exact tail.entry_running finished
    obtain ⟨middle, same, relation⟩ := eval_replay (base := base) sub (allowed op fetch) success
    rw [eval] at same relation
    obtain ⟨memory, refines, suffix⟩ := ih finished relation
    have actualFetch := fetch_replay (base := base) sub fetch
    refine ⟨memory, refines, .more code ⟨op, running, actualFetch, same, ?_⟩ ?_ suffix⟩
    · rw [access_setMem, traceEq]
    · intro alternative fetched
      cases Option.some.inj (fetched.symm.trans actualFetch)
      exact allowed op fetch

end Snappy.FrameCompress.ARM64
