import SnappyModels.ReadLengthX86Trace

namespace Snappy.ReadLength.X86_64
open X86

theorem Retirement.deterministic {base : Val} {s t u : Cpu} {a b : List Access}
    (left : Retirement base a s t) (right : Retirement base b s u) :
    t = u ∧ a = b := by
  obtain ⟨l, fetchedL, evalL, accessL, _⟩ := left.executed
  obtain ⟨r, fetchedR, evalR, accessR, _⟩ := right.executed
  have same := Option.some.inj (fetchedL.symm.trans fetchedR)
  subst r
  exact ⟨evalL.symm.trans evalR, accessL.trans accessR.symm⟩

/-- Maximal invocation traces agree on both observations and final state.
The cutoff is the first control transfer outside the reviewed image. -/
theorem Path.unique {base : Val} {s t u : Cpu} {a b : List (List Access)}
    (left : Path base a s t) (right : Path base b s u)
    (endL : fetch base t = none) (endR : fetch base u = none) :
    t = u ∧ a = b := by
  induction left generalizing b u with
  | refl =>
    cases right with
    | refl => exact ⟨rfl, rfl⟩
    | step retired _ =>
      obtain ⟨site, found, _⟩ := retired.executed
      rw [endL] at found
      contradiction
  | step retired _ ih =>
    cases right with
    | refl =>
      obtain ⟨site, found, _⟩ := retired.executed
      rw [endR] at found
      contradiction
    | step other tail =>
      obtain ⟨same, access⟩ := retired.deterministic other
      cases same
      obtain ⟨final, traces⟩ := ih tail endL endR
      exact ⟨final, by rw [access, traces]⟩

def outsideImage (base pc : Val) : Prop :=
  siteAt (pc - base).toNat = none

theorem fetch_outside {base : Val} {s : Cpu} (outside : outsideImage base s.rip) :
    fetch base s = none := by
  unfold outsideImage at outside
  unfold fetch
  rw [outside]
  rfl

end Snappy.ReadLength.X86_64
