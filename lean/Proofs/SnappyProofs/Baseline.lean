/-! The §8 `equal` statement for callable Snappy core routines. A target
contract provides the machine's complete calls, its observed trace, caller
grants, the reference postcondition and the preserved ownership and ABI state. -/

namespace SnappyProofs

universe u v

structure CoreContract (State : Type u) (Trace : Type v) where
  entry : State → Prop
  runs : State → State → Nat → Trace → Prop
  bound : State → Nat
  reference : State → State → Prop
  footprint : State → State → Trace → Prop
  abi : State → State → Prop
  effects : State → State → Prop
  publicEq : State → State → Prop
  protectedEq : State → State → Prop
  sameOutcome : State → State → Prop

/-- A completed call satisfies its reference and machine obligations. The
public trace determines instruction cost and addressing. The protected view
fixes the input, code, owned state and required ABI inputs during a call. -/
structure Equal {State : Type u} {Trace : Type v} (c : CoreContract State Trace) : Prop where
  terminates : ∀ start, c.entry start → ∃ final steps trace, c.runs start final steps trace
  correct : ∀ {start final steps trace}, c.entry start → c.runs start final steps trace →
    steps ≤ c.bound start ∧ c.reference start final ∧ c.footprint start final trace ∧
      c.abi start final ∧ c.effects start final
  publicTrace : ∀ {left right leftFinal rightFinal leftSteps rightSteps leftTrace rightTrace},
    c.entry left → c.entry right → c.publicEq left right →
    c.runs left leftFinal leftSteps leftTrace → c.runs right rightFinal rightSteps rightTrace →
    leftSteps = rightSteps ∧ leftTrace = rightTrace
  isolated : ∀ {left right leftFinal rightFinal leftSteps rightSteps leftTrace rightTrace},
    c.entry left → c.entry right → c.protectedEq left right →
    c.runs left leftFinal leftSteps leftTrace → c.runs right rightFinal rightSteps rightTrace →
    leftSteps = rightSteps ∧ leftTrace = rightTrace ∧ c.sameOutcome leftFinal rightFinal

end SnappyProofs
