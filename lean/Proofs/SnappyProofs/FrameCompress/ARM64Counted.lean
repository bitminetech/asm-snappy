import SnappyProofs.FrameCompress.ARM64Machine
import SnappyProofs.FrameCompress.ARM64Expected
import SnappyProofs.FrameCompress.ARM64OpFrame

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)
open Snappy.ReadLength.ARM64 (Region)

/-- Counted retirable paths remember their actual data accesses and the code
region restriction on the state before each instruction. -/
inductive Counted (base : Addr) (inside : Addr → Prop) : State → State → Nat → List Access → Prop where
  | done : Counted base inside s s 0 []
  | more (code : inside before.pc) (first : Retired base before mid seen)
      (allowed : ∀ op, (program base).fetchMem before.mem before.pc = some op → boundedOp op = true)
      (tail : Counted base inside mid after count rest) :
    Counted base inside before after (count + 1) (seen ++ rest)

theorem Counted.append {base : Addr} {inside : Addr → Prop} {s m t : State} {n k : Nat}
    {xs ys : List Access} (first : Counted base inside s m n xs) (tail : Counted base inside m t k ys) :
    Counted base inside s t (n + k) (xs ++ ys) := by
  induction first with
  | done => simpa using tail
  | more code first allowed _ rest =>
    simpa only [Nat.succ_add, List.append_assoc] using Counted.more code first allowed (rest tail)

private theorem wrapper_bounded : ∀ i : Fin Image.arm64Words.length,
    (decoded i).any boundedOp = true := by
  decide +kernel

theorem LocalPath.counted {base : Addr} {inside : Addr → Prop} {s t : State} {count : Nat} {trace : List Access}
    (code : ∀ i : Fin Image.arm64Words.length, inside (base + BitVec.ofNat 64 (4 * i.val)))
    (path : LocalPath base count trace s t) : Counted base inside s t count trace := by
  induction path with
  | done => exact .done
  | @next before after n rest op i pc decoded image live _ tail =>
    have physical := fetch image i
    rw [decoded, ← pc] at physical
    have allowed := wrapper_bounded i
    rw [decoded] at allowed
    refine .more (pc ▸ code i) ⟨op, live, physical, rfl, rfl⟩ ?_ tail
    intro other same
    cases Option.some.inj (same.symm.trans physical)
    exact allowed

theorem Retired.deterministic {base : Addr} {s t u : State} {a b : List Access}
    (left : Retired base s t a) (right : Retired base s u b) : t = u ∧ a = b := by
  obtain ⟨op, _, fetched, evaluated, reads⟩ := left
  obtain ⟨other, _, same, eval, obs⟩ := right
  have equal := Option.some.inj (fetched.symm.trans same)
  subst other
  exact ⟨evaluated.symm.trans eval, reads.trans obs.symm⟩

theorem Counted.complete {base stop : Addr} {inside : Addr → Prop} {s t : State}
    {count : Nat} {trace : List Access} (run : Counted base inside s t count trace)
    (endPC : t.pc = stop) (outside : ¬inside stop) (nonempty : 0 < count) :
    CompleteTrace base stop s t count trace := by
  induction run with
  | done => omega
  | @more before mid after seen n rest code first _ tail ih =>
    cases tail with
    | done =>
      simpa only [List.append_nil] using CompleteTrace.returned endPC first
    | more nextCode next _ rest =>
      have beyond : mid.pc ≠ stop := by
        intro same
        exact outside (same ▸ nextCode)
      exact .more beyond first (ih endPC (by omega))

theorem CompleteTrace.deterministic {base stop : Addr} {s t u : State} {n m : Nat} {a b : List Access}
    (left : CompleteTrace base stop s t n a) (right : CompleteTrace base stop s u m b) :
    t = u ∧ n = m ∧ a = b := by
  induction left generalizing u m b with
  | returned atStop last =>
    cases right with
    | returned _ other =>
      have deterministic := last.deterministic other
      exact ⟨deterministic.1, rfl, deterministic.2⟩
    | more away first _ =>
      have same := (last.deterministic first).1
      exact (away (same ▸ atStop)).elim
  | more away first leftRest ih =>
    cases right with
    | returned atStop last =>
      have same := (first.deterministic last).1
      exact (away (same.symm ▸ atStop)).elim
    | more _ other rightRest =>
      obtain ⟨rfl, rfl⟩ := first.deterministic other
      obtain ⟨rfl, rfl, rfl⟩ := ih rightRest
      exact ⟨rfl, rfl, rfl⟩

end Snappy.FrameCompress.ARM64
