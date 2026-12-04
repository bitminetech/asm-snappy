import SnappyProofs.CompressBlock.ARM64Replay
import SnappyProofs.CompressBlock.ARM64AllowedTrace
import SnappyProofs.CompressBlock.ARM64Effects

namespace Snappy.CompressBlock.ARM64

open Arm64

set_option linter.unusedSimpArgs false

private theorem write8_ready (m : Memory) (writeAt loc : Addr) (value : BitVec 8)
    (h : loc = writeAt ∨ m.isLazyFree loc = false) :
    (m.write8 writeAt value).isLazyFree loc = false := by
  by_cases eq : loc = writeAt
  · subst loc
    cases hp : m.rawPerm writeAt <;> simp [Memory.write8, Memory.isLazyFree, hp]
  · simpa [Memory.write8, Memory.isLazyFree, eq] using h.resolve_left eq

private theorem write_size_ready (m : Memory) (width : MemWidth) (dest loc value : Addr)
    (h : (Access.write dest width.bytes).Writes loc ∨ m.isLazyFree loc = false) :
    (m.writeSized width dest value).isLazyFree loc = false := by
  rcases h with ⟨i, hi, eq⟩ | ready
  · cases width
    · change i < 1 at hi
      have index : i = 0 := by omega
      subst i
      exact write8_ready _ _ _ _ (.inl (by simpa using eq))
    · change i < 2 at hi
      have index : i = 0 ∨ i = 1 := by omega
      unfold Memory.writeSized Memory.write16
      rcases index with rfl | rfl <;>
        (repeat first | exact write8_ready _ _ _ _ (.inl eq) | apply write8_ready; right)
    · change i < 4 at hi
      have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      unfold Memory.writeSized Memory.write32
      rcases index with rfl | rfl | rfl | rfl <;>
        (repeat first | exact write8_ready _ _ _ _ (.inl eq) | apply write8_ready; right)
    · change i < 8 at hi
      have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      unfold Memory.writeSized Memory.write64
      rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (repeat first | exact write8_ready _ _ _ _ (.inl eq) | apply write8_ready; right)
  · cases width
    · exact write8_ready _ _ _ _ (.inr ready)
    · unfold Memory.writeSized Memory.write16
      iterate 2 apply write8_ready; right
      exact ready
    · unfold Memory.writeSized Memory.write32
      iterate 4 apply write8_ready; right
      exact ready
    · unfold Memory.writeSized Memory.write64
      iterate 8 apply write8_ready; right
      exact ready

private theorem read_raw_lazy (m n : Memory) (a : Addr) (h : m.cells a = n.cells a) :
    m.isLazyFree a = n.isLazyFree a := by
  unfold Memory.isLazyFree
  rw [h]

private theorem step_write_ready {base : Addr} {s t : State} {op : Instr}
    (step : Retirement base op s t) (location : Addr)
    (h : ∃ event ∈ dataAccess s op, event.Writes location) :
    t.mem.isLazyFree location = false := by
  have live := step.afterRunning
  rw [← step.evaluated] at live ⊢
  cases op
  case str width rt mode =>
    change (execStr width rt mode s).status = .Running at live
    have alignment := success_enabled live
    rcases ea : evalAddrMode s mode with ⟨addr, wb⟩
    rcases h with ⟨event, occurs, written⟩
    simp only [dataAccess, ea, List.mem_singleton] at occurs
    subst event
    have grant : s.mem.canWrite addr width.bytes = true := by
      apply success_enabled (s := s) (message := "permission fault")
      simpa only [execStr, ea, alignment, Bool.not_true, Bool.false_eq_true, ite_false] using live
    have access := write_size_ready s.mem width addr location (s.readReg64 rt) (.inl written)
    simp only [Program.evalInst, execInstWithSvc, execStr, ea, alignment, grant,
      Bool.not_true, Bool.false_eq_true, ite_false]
    cases wb with
    | none => exact access
    | some p => cases p; exact access
  case stp w rt rt' mode =>
    change (execStp w rt rt' mode s).status = .Running at live
    rw [stp_body] at live
    have alignment := success_enabled live
    rcases ea : evalAddrMode s mode with ⟨addr, wb⟩
    let sz := pairSize w
    let next := addr + pairStep w
    have grant : (s.mem.canWrite addr sz.bytes && s.mem.canWrite next sz.bytes) = true := by
      apply success_enabled (s := s) (message := "permission fault")
      simpa only [storePairBody, ea, alignment, sz, next, Bool.not_true, Bool.false_eq_true, ite_false] using live
    dsimp only [sz, next] at grant
    have written : (Access.write addr sz.bytes).Writes location ∨ (Access.write next sz.bytes).Writes location := by
      rcases h with ⟨event, occurs, wrote⟩
      simp only [dataAccess, ea, List.mem_cons, List.not_mem_nil, or_false] at occurs
      rcases occurs with rfl | rfl
      · left; cases w <;> exact wrote
      · right; cases w <;> exact wrote
    let first := s.mem.writeSized sz addr (s.readReg64 rt)
    have stores : (first.writeSized sz next (s.readReg64 rt')).isLazyFree location = false := by
      rcases written with one | two
      · exact write_size_ready first sz next location _ (.inr (write_size_ready s.mem sz addr location _ (.inl one)))
      · exact write_size_ready first sz next location _ (.inl two)
    change (execStp w rt rt' mode s).mem.isLazyFree location = false
    rw [stp_body]
    simp only [storePairBody, ea, alignment, grant, Bool.not_true, Bool.false_eq_true, ite_false]
    cases wb with
    | none => exact stores
    | some p => cases p; exact stores
  all_goals
    rcases h with ⟨event, present, written⟩
    simp only [dataAccess, List.mem_cons, List.not_mem_nil, or_false] at present <;>
      first | contradiction | (rcases present with rfl | rfl <;> contradiction)

private theorem step_ready {base : Addr} {s t : State} {op : Instr}
    (step : Retirement base op s t) (a : Addr)
    (h : (∃ event ∈ observation s t op, event.Writes a) ∨ s.mem.isLazyFree a = false) :
    t.mem.isLazyFree a = false := by
  classical
  by_cases wrote : ∃ event ∈ dataAccess s op, event.Writes a
  · exact step_write_ready step a wrote
  · have untouched : NoWriteAt a (observation s t op) := by
      intro event seen touched
      simp only [observation, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with (rfl | data) | rfl
      · exact touched
      · exact wrote ⟨event, data, touched⟩
      · exact touched
    have equal := read_raw_lazy _ _ _ (step.frame a untouched)
    rcases h with ⟨event, seen, changed⟩ | old
    · exact (untouched event seen changed).elim
    · exact equal.trans old

theorem Invocation.was_written {base : Addr} {s t : State} {n : Nat} {trace : List Access}
    (run : Invocation base s t n trace) (a : Addr)
    (h : (∃ event ∈ trace, event.Writes a) ∨ s.mem.isLazyFree a = false) :
    t.mem.isLazyFree a = false := by
  induction run with
  | returned last => exact step_ready last a h
  | executed first _ _ ih =>
    apply ih
    rcases h with ⟨event, seen, written⟩ | old
    · rcases List.mem_append.mp seen with past | future
      · exact .inr (step_ready first a (.inl ⟨event, past, written⟩))
      · exact .inl ⟨event, future, written⟩
    · exact .inr (step_ready first a (.inr old))

theorem Invocation.permissions {base : Addr} {s t : State} {n : Nat} {trace : List Access}
    (run : Invocation base s t n trace) (a : Addr) : t.mem.perm a = s.mem.perm a := by
  induction run with
  | returned last => exact last.permissions a
  | executed first _ _ ih => exact ih.trans (first.permissions a)

end Snappy.CompressBlock.ARM64
