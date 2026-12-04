import SnappyProofs.UncompressBlock.X86_64Position

namespace Snappy.UncompressBlock.X86_64

open X86

/-- A complete run retires actual decoded instructions and reaches the
caller's continuation. The return word is part of the trusted entry span. -/
def Completed (initial : CallState) (final : Cpu) (trace : List (List Access)) : Prop :=
  Traced initial.cpu.rip trace initial.cpu final ∧ final.rip = callerLink initial.cpu

theorem Retired.deterministic {base : Val} {state left right : Cpu} {leftEvent rightEvent : List Access}
    (a : Retired base leftEvent state left) (b : Retired base rightEvent state right) :
    left = right ∧ leftEvent = rightEvent := by
  obtain ⟨first, fetchLeft, stepLeft, eventLeft⟩ := a.actual
  obtain ⟨second, fetchRight, stepRight, eventRight⟩ := b.actual
  have matching := Option.some.inj (fetchLeft.symm.trans fetchRight)
  subst second
  exact ⟨stepLeft.symm.trans stepRight, eventLeft.trans eventRight.symm⟩

private theorem cannot_fetch_caller {initial : CallState} (entry : CallEntry initial)
    {state final : Cpu} {event : List Access} (arrived : state.rip = callerLink initial.cpu) :
    ¬ Retired initial.cpu.rip event state final := by
  intro retired
  obtain ⟨site, known, location, _, _⟩ := retired.selected
  have extent := site_within known
  have hasBytes : 0 < site.bytes.length := by
    have positive : sites.all (fun site => 0 < site.bytes.length) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp positive site known)
  exact entry.stackReturnOutside ⟨site.offset, by omega, arrived.symm.trans location⟩

theorem complete_unique {initial : CallState} (entry : CallEntry initial)
    {state left right : Cpu} {leftTrace rightTrace : List (List Access)}
    (leftPath : Traced initial.cpu.rip leftTrace state left) (leftAt : left.rip = callerLink initial.cpu)
    (rightPath : Traced initial.cpu.rip rightTrace state right) (rightAt : right.rip = callerLink initial.cpu) :
    left = right ∧ leftTrace = rightTrace := by
  induction leftPath generalizing right rightTrace with
  | done state =>
    cases rightPath with
    | done => exact ⟨rfl, rfl⟩
    | next first _ => exact False.elim (cannot_fetch_caller entry leftAt first)
  | next first _ ih =>
    cases rightPath with
    | done => exact False.elim (cannot_fetch_caller entry rightAt first)
    | next other path =>
      obtain ⟨middle, event⟩ := first.deterministic other
      cases middle
      cases event
      obtain ⟨result, trace⟩ := ih leftAt path rightAt
      exact ⟨result, by rw [trace]⟩

end Snappy.UncompressBlock.X86_64
