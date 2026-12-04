import SnappyProofs.Compress.RISCV64Loop

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

namespace Snappy.Compress.RISCV64

open Snappy.ReadLength.RISCV64 (Event)
open SnappyProofs.RISCV64Scalar

theorem encoderCallsPublic {left right : Invocation} (same : left.place = right.place)
    {a b finish : Cursor left} {u v done : Cursor right} {raw : Encoder.Image}
    {processed written : Nat} {bytes₁ bytes₂ : ByteArray} {trace₁ trace₂ : List Event}
    (stepA : ChunkStep left raw a b finish processed written bytes₁ trace₁)
    (stepB : ChunkStep right raw u v done processed written bytes₂ trace₂) :
    Encoder.PublicEq (encoderCall left b processed written) (encoderCall right v processed written) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change encoderBase left.place.code = encoderBase right.place.code
    rw [same]
  · change b.cpu.reg 1 = v.cpu.reg 1
    rw [stepA.callSetup.continuation, stepB.callSetup.continuation, same]
  · change b.cpu.reg 2 = v.cpu.reg 2
    rw [stepA.callStack, stepB.callStack, same]
  · simp [encoderCall, same]
  · simp [encoderCall, same]
  · simp [encoderCall, same]
  · simp [encoderCall, same]
  · simp [encoderCall, same]
  · simp [encoderCall, same]

theorem loopPublic {left right : Invocation} (same : left.place = right.place)
    {raw : Encoder.Image} (verified : Encoder.Verified raw)
    {l₀ l₁ : Cursor left} {r₀ r₁ : Cursor right}
    {processed : Nat} {initial output₁ output₂ : List UInt8} {trace₁ trace₂ : List Event}
    (a : LoopRun left raw l₀ processed initial trace₁ l₁ output₁)
    (b : LoopRun right raw r₀ processed initial trace₂ r₁ output₂) :
    trace₁ = trace₂ ∧ output₁ = output₂ := by
  cases left with
  | mk l lm lc lt =>
    cases right with
    | mk r rm rc rt =>
      change l = r at same
      subst r
      induction a generalizing r₀ r₁ trace₂ output₂ with
      | @done cur finish serialized prior step result fixed =>
        cases b with
        | done other stepOther resultOther otherFixed => exact ⟨rfl, rfl⟩
        | next before more step suffix => exact False.elim (Nat.lt_irrefl _ more)
      | @next cur caller after final processed encoded serialized emitted trace₁ tail₁ prior more part rest ih =>
        cases b with
        | done before step result fixed => exact False.elim (Nat.lt_irrefl _ more)
        | @next rcur rcaller rafter rfinal _ _ rserialized remitted trace₂ tail₂ rprior rmore rpart rrest =>
          have publicCall := encoderCallsPublic (by rfl) part rpart
          obtain ⟨lmid, lresult, _, _⟩ := part.callResult
          obtain ⟨rmid, rresult, _, _⟩ := rpart.callResult
          obtain ⟨matched, equalBytes⟩ := verified.publicOutcome _ _ part.callEntry rpart.callEntry publicCall
            lresult.result rresult.result
          subst remitted
          obtain ⟨suffix, output⟩ := ih rrest
          exact ⟨by rw [matched, suffix], output⟩

end Snappy.Compress.RISCV64
