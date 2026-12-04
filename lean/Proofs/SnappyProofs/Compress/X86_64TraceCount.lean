import SnappyProofs.Compress.X86_64Path

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Site readOperandAccess)

def isRetirement : Access → Bool
  | .retire _ => true
  | _ => false

private theorem operand_no_retirement (cpu : Cpu) (width : Size) (next : Val) (source : Operand) :
    (readOperandAccess width cpu next source).countP isRetirement = 0 := by
  cases source <;> rfl

private theorem data_no_retirement (site : Site) (cpu : Cpu) :
    (site.dataAccesses cpu).countP isRetirement = 0 := by
  unfold Site.dataAccesses
  split <;> simp [isRetirement, operand_no_retirement, List.countP_append]

private theorem observation_one (site : Site) (before after : Cpu) :
    (site.observation before after).countP isRetirement = 1 := by
  simp [Site.observation, isRetirement, List.countP_append, data_no_retirement]

private theorem wrapper_one (site : Site) (before after : Cpu) :
    (wrapperObservation site before after).countP isRetirement = 1 := by
  unfold wrapperObservation
  split
  · rfl
  · exact observation_one site before after

theorem Retired.count {base : Val} {s t : Cpu} {events : List Access} (r : Retired base s t events) :
    events.countP isRetirement = 1 := by
  have actual := r.actual
  unfold linkedStep at actual
  cases localImage : fetch base s with
  | some site =>
    rw [localImage] at actual
    rw [← (Prod.mk.inj (Option.some.inj actual)).2]
    exact wrapper_one _ _ _
  | none =>
    rw [localImage] at actual
    cases raw : Block.fetch (blockBase base) s with
    | none => rw [raw] at actual; cases actual
    | some site =>
      rw [raw] at actual
      rw [← (Prod.mk.inj (Option.some.inj actual)).2]
      exact observation_one _ _ _

theorem Path.count {base : Val} {s t : Cpu} {steps : Nat} {events : List Access}
    (run : Path base s t steps events) : events.countP isRetirement = steps := by
  induction run with
  | done => rfl
  | more first _ ih => rw [List.countP_append, first.count, ih, Nat.add_comm]

end Snappy.Compress.X86_64
