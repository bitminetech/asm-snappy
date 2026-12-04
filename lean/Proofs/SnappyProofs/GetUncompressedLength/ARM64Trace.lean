import SnappyProofs.GetUncompressedLength.ARM64Stack

namespace Snappy.GetUncompressedLength.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Event Access pairAccess)

private def wrapperReads (row : PublicRow) : List Access :=
  match row.site.val with
  | 8 => [⟨row.header.getD 0 + 8#64, 8⟩]
  | 10 => [⟨row.header.getD 0 + 16#64, 8⟩]
  | 16 => [⟨row.sp + 112#64, 8⟩]
  | 18 => pairAccess (row.sp + 80#64)
  | 19 => pairAccess (row.sp + 64#64)
  | 20 => pairAccess (row.sp + 48#64)
  | 21 => pairAccess (row.sp + 32#64)
  | 22 => pairAccess (row.sp + 16#64)
  | 23 => pairAccess row.sp
  | _ => []

private def wrapperWrites (row : PublicRow) : List Access :=
  match row.site.val with
  | 0 => pairAccess (row.sp - 128#64)
  | 2 => pairAccess (row.sp + 16#64)
  | 3 => pairAccess (row.sp + 32#64)
  | 4 => pairAccess (row.sp + 48#64)
  | 5 => pairAccess (row.sp + 64#64)
  | 6 => pairAccess (row.sp + 80#64)
  | 11 => pairAccess (row.sp + 96#64)
  | 17 => [⟨row.output.getD 0, 8⟩]
  | _ => []

def observedProjection (base : Addr) (row : PublicRow) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * row.site.val), Image.arm64Words[row.site], wrapperReads row,
    wrapperWrites row, row.sp⟩

/-- Observation of a wrapper instruction using its live stack and operand registers. -/
def observedSite (base : Addr) (index : Fin Image.arm64Words.length) (s : State) : Event :=
  observedProjection base (projectRow (index, s))

inductive ProgramSite
  | wrapper (index : Fin Image.arm64Words.length)
  | reader (index : Fin Snappy.ReadLength.Image.arm64Words.length)

def ProgramSite.observe (base : Addr) (s : State) : ProgramSite → Event
  | .wrapper index => observedSite base index s
  | .reader index => Snappy.ReadLength.ARM64.observedSite (base + readerDelta) index.val s

structure Retirement (base : Addr) (event : Event) (s t : State) : Prop where
  actual : Step (program base) s t
  located : ∃ site : ProgramSite, s.pc = (site.observe base s).pc ∧ event = site.observe base s

inductive TracePath (base : Addr) : List Event → State → State → Prop
  | refl (s : State) : TracePath base [] s s
  | step {event : Event} {trace : List Event} {s t u : State} :
      Retirement base event s t → TracePath base trace t u → TracePath base (event :: trace) s u

theorem TracePath.append {base : Addr} {head tail : List Event} {s t u : State}
    (one : TracePath base head s t) (two : TracePath base tail t u) : TracePath base (head ++ tail) s u := by
  induction one with
  | refl => exact two
  | step first _ ih => exact .step first (ih two)

/-- The separately proved callee emits its original observations within the
combined loaded wrapper and helper image. -/
theorem embed_reader {base : Addr} {trace : List Event} {s t : State}
    (path : Snappy.ReadLength.ARM64.Path (base + readerDelta) trace s t) :
    TracePath base trace s t := by
  induction path with
  | refl => exact .refl _
  | step retired _ ih =>
    obtain ⟨index, _, pc, _, _, _, event⟩ := retired.instruction
    exact .step ⟨local_reader_step retired.actual, ⟨.reader index, pc, event⟩⟩ ih

theorem wrapper_step {base : Addr} {s t : State} (index : Fin Image.arm64Words.length)
    (step : Step (program base) s t) (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val)) :
    TracePath base [observedSite base index s] s t :=
  .step ⟨step, ⟨.wrapper index, pc, rfl⟩⟩ (.refl _)

theorem WrapperSteps.observations {base : Addr} {rows : List WrapperRow} {s t : State}
    (run : WrapperSteps base rows s t) : TracePath base
      (rows.map fun row => observedSite base row.1 row.2) s t := by
  induction run with
  | done => exact .refl _
  | step index pc actual _ ih =>
    exact .step ⟨actual, ⟨.wrapper index, pc, rfl⟩⟩ ih

theorem WrapperSteps.projected {base : Addr} {rows : List WrapperRow} {schedule : List PublicRow}
    {s t : State} (run : WrapperSteps base rows s t) (publicRows : rows.map projectRow = schedule) :
    TracePath base (schedule.map (observedProjection base)) s t := by
  rw [← publicRows, List.map_map]
  exact run.observations

theorem ProgramSite.pc_independent (base : Addr) (site : ProgramSite) (s t : State) :
    (site.observe base s).pc = (site.observe base t).pc := by
  cases site <;> rfl

theorem TracePath.eventSite {base : Addr} {events : List Event} {s t : State} (run : TracePath base events s t)
    {event : Event} (member : event ∈ events) : ∃ row state, event = ProgramSite.observe base state row := by
  induction run with
  | refl => cases member
  | step one _ ih =>
    rcases List.mem_cons.mp member with same | rest
    · obtain ⟨site, _, located⟩ := one.located
      exact ⟨site, _, same.trans located⟩
    · exact ih rest

private theorem index_unique {n : Nat} (bound : n ≤ 25) (base : Addr) {i j : Fin n}
    (same : base + BitVec.ofNat 64 (4 * i.val) = base + BitVec.ofNat 64 (4 * j.val)) : i = j := by
  have ilt := i.isLt
  have jlt := j.isLt
  have words := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * i.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * j.val < 2 ^ 64)] at words
  exact Fin.ext (by omega)

private theorem locations_apart (base : Addr) (i : Fin Image.arm64Words.length)
    (j : Fin Snappy.ReadLength.Image.arm64Words.length) :
    base + BitVec.ofNat 64 (4 * i.val) ≠ base + readerDelta + BitVec.ofNat 64 (4 * j.val) := by
  intro mixed
  have ilt : i.val < 25 := i.isLt
  have jlt : j.val < 24 := j.isLt
  have shift : readerDelta = BitVec.ofNat 64 (2 ^ 64 - 1760) := by decide +kernel
  rw [BitVec.add_assoc, shift, ← BitVec.ofNat_add] at mixed
  have numbers := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp mixed)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * i.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1760 + 4 * j.val < 2 ^ 64)] at numbers
  omega

theorem observation_unique (base : Addr) (s : State) {left right : ProgramSite}
    (same : (left.observe base s).pc = (right.observe base s).pc) : left = right := by
  cases left with
  | wrapper i =>
    cases right with
    | wrapper j => exact congrArg ProgramSite.wrapper (index_unique (by decide) base same)
    | reader j => exact False.elim (locations_apart base i j same)
  | reader i =>
    cases right with
    | wrapper j => exact False.elim (locations_apart base j i same.symm)
    | reader j => exact congrArg ProgramSite.reader (index_unique (by decide) (base + readerDelta) same)

private theorem no_hooks (base pc : Addr) : (program base).externAt? pc = none := rfl

theorem Retirement.deterministic {base : Addr} {s t u : State} {e f : Event}
    (first : Retirement base e s t) (second : Retirement base f s u) : e = f ∧ t = u := by
  obtain ⟨left, atLeft, rfl⟩ := first.located
  obtain ⟨right, atRight, rfl⟩ := second.located
  have observation := observation_unique base s (atLeft.symm.trans atRight)
  refine ⟨by rw [observation], ?_⟩
  have h1 := first.actual
  have h2 := second.actual
  cases h1 <;> cases h2 <;> simp_all [no_hooks]

/-- The completed invocation stops on its first visit to the caller link. -/
def CompletedTrace (base stop : Addr) : List Event → State → State → Prop
  | [], s, t => s = t ∧ t.pc = stop
  | event :: rest, s, t =>
    ∃ next, s.pc ≠ stop ∧ Retirement base event s next ∧ CompletedTrace base stop rest next t

theorem TracePath.completed {base stop : Addr} {trace : List Event} {s t : State}
    (path : TracePath base trace s t) (terminal : t.pc = stop)
    (early : ∀ event ∈ trace, event.pc ≠ stop) : CompletedTrace base stop trace s t := by
  induction path with
  | refl => exact ⟨rfl, terminal⟩
  | step retired _ ih =>
    obtain ⟨site, actual, observation⟩ := retired.located
    have different := early _ List.mem_cons_self
    rw [observation, ← actual] at different
    exact ⟨_, different, retired, ih terminal
      (fun event member => early event (List.mem_cons_of_mem _ member))⟩

theorem CompletedTrace.deterministic {base stop : Addr} {left right : List Event} {s t u : State}
    (first : CompletedTrace base stop left s t) (second : CompletedTrace base stop right s u) :
    left = right ∧ t = u := by
  induction left generalizing right s with
  | nil =>
    obtain ⟨rfl, terminal⟩ := first
    cases right with
    | nil => exact ⟨rfl, second.1⟩
    | cons head tail =>
      obtain ⟨_, early, _, _⟩ := second
      exact False.elim (early terminal)
  | cons head tail ih =>
    obtain ⟨next, early, retired, following⟩ := first
    cases right with
    | nil =>
      obtain ⟨rfl, terminal⟩ := second
      exact False.elim (early terminal)
    | cons other others =>
      obtain ⟨otherNext, _, otherStep, otherPath⟩ := second
      obtain ⟨event, states⟩ := retired.deterministic otherStep
      subst other otherNext
      obtain ⟨rest, final⟩ := ih following otherPath
      exact ⟨congrArg (List.cons head) rest, final⟩

end Snappy.GetUncompressedLength.ARM64
