import SnappyProofs.Compress.ARM64Path
import SnappyProofs.Compress.ARM64Environment
import SnappyProofs.CompressBlock.ARM64Replay
import SnappyProofs.CompressBlock.ARM64AllowedTrace

namespace Snappy.Compress.ARM64

open Arm64
open Snappy.CompressBlock.ARM64
  (MemRefines permitted image_permitted runLdr runStr runLdp runStp)

theorem source_ordinary {base pc : Addr} {op : Instr} (site : CodeDecode base pc op) :
    Ordinary op = true ∨ permitted op = true := by
  rcases site with ⟨i, _, code⟩ | ⟨i, _, code⟩
  · have accepted := linked_ordinary i
    rw [code] at accepted
    exact .inl accepted
  · have accepted := image_permitted i
    rw [code] at accepted
    exact .inr accepted

private theorem read_reg (s : State) (m : Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := by cases r <;> rfl

private theorem read_width (s : State) (m : Memory) (w : Width) (r : Reg) :
    (s.setMem m).readReg w r = s.readReg w r := by
  cases w <;> simp [State.readReg, State.readReg32, read_reg]

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem eval_replay {base : Addr} {s : State} {full : Memory} {op : Instr}
    (sub : MemRefines s.mem full) (allowed : Ordinary op = true ∨ permitted op = true)
    (success : ((program base).evalInst op s).status = .Running) :
    ∃ nextFull, (program base).evalInst op (s.setMem full) = ((program base).evalInst op s).setMem nextFull ∧
      MemRefines ((program base).evalInst op s).mem nextFull := by
  cases op <;> try (rcases allowed with no | no <;> contradiction)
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
  cases op <;> simp only [instructionAccess, same, show (s.setMem m).pc = s.pc from rfl]

theorem fetch_replay {base : Addr} {s : State} {full : Memory} {op : Instr}
    (sub : MemRefines s.mem full) (fetched : (program base).fetchMem s.mem s.pc = some op) :
    (program base).fetchMem full s.pc = some op := by
  have changeFetch (m : Memory) : (program base).fetchMem m s.pc =
      (if s.pc.toNat % 4 ≠ 0 then none else if !m.canExec s.pc 4 then none else decode (m.read32 s.pc)) := by rfl
  rw [changeFetch] at fetched ⊢
  split at fetched
  · contradiction
  · next aligned =>
    rw [ite_eq_right aligned]
    split at fetched
    · contradiction
    · next executable =>
      have granted : s.mem.canExec s.pc 4 = true := by
        cases h : s.mem.canExec s.pc 4 <;> simp_all
      simp [sub.canExec granted, ← sub.readOpcode granted, fetched]

theorem ActualPath.entry_running {base : Addr} {n : Nat} {trace : List Access} {s t : State}
    (path : ActualPath base n trace s t) (finished : t.status = .Running) : s.status = .Running := by
  cases path with
  | stop => exact finished
  | step _ running _ _ => exact running

theorem ActualPath.replay {base : Addr} {n : Nat} {trace : List Access} {s t : State}
    (path : ActualPath base n trace s t) (finished : t.status = .Running)
    {full : Memory} (sub : MemRefines s.mem full) :
    ∃ memory, MemRefines t.mem memory ∧ ActualPath base n trace (s.setMem full) (t.setMem memory) := by
  induction path generalizing full with
  | stop s => exact ⟨full, sub, .stop _⟩
  | @step first final steps accesses op link running fetched tail ih =>
    obtain ⟨middle, executes, nextRefines⟩ := eval_replay (base := base) sub (source_ordinary link)
      (tail.entry_running finished)
    obtain ⟨memory, refined, suffix⟩ := ih finished nextRefines
    have follow : ActualPath base steps accesses ((program base).evalInst op (first.setMem full))
        (final.setMem memory) := executes.symm ▸ suffix
    have step := ActualPath.step (base := base) (first := first.setMem full) link running (fetch_replay (s := first) sub fetched) follow
    simpa only [access_setMem] using And.intro refined step |> Exists.intro memory

end Snappy.Compress.ARM64
