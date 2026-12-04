import SnappyModels.ReadLengthARM64Schedule

namespace Snappy.ReadLength.ARM64

open Arm64

def observedSite (base : Addr) (i : Nat) (s : State) : Event :=
  site base i s.sp
    (if i = 0 then pairAccess (s.readReg64 .x0)
     else if i = 6 then [⟨s.readReg64 .x2 + s.readReg64 .x6, 1⟩] else [])
    (if i = 19 then pairAccess (s.readReg64 .x1) else [])

/-- Retirement is tied to the pinned fetch and evaluator. The program counter
and all access addresses are computed from the pre-instruction state. -/
structure Retirement (base : Addr) (event : Event) (s t : State) : Prop where
  actual : Arm64.Step (program base) s t
  instruction : ∃ (index : Fin Image.arm64Words.length) (inst : Instr),
    s.pc = base + BitVec.ofNat 64 (4 * index.val) ∧
      (program base).fetchMem s.mem s.pc = some inst ∧
      decode Image.arm64Words[index] = some inst ∧
      t = (program base).evalInst inst s ∧ event = observedSite base index.val s

inductive Path (base : Addr) : List Event → State → State → Prop where
  | refl (s : State) : Path base [] s s
  | step {event : Event} {trace : List Event} {s t u : State} :
      Retirement base event s t → Path base trace t u → Path base (event :: trace) s u

theorem appendPath {base : Addr} {a b : List Event} {s t u : State}
    (head : Path base a s t) (tail : Path base b t u) : Path base (a ++ b) s u := by
  induction head with
  | refl => exact tail
  | step step _ ih => exact Path.step step (ih tail)

theorem Path.machine {base : Addr} {s t : State} {trace : List Event}
    (path : Path base trace s t) : Arm64.Steps (program base) s t := by
  induction path with
  | refl => exact .refl _
  | step retired _ ih => exact .step retired.actual ih

def callerFrame (s : State) : State :=
  { s with
    regs := ⟨fun i => if i.toNat ≤ 8 then 0 else s.regs.read i⟩
    pc := 0
    pstate := .zero
    mem := .empty
    status := .Running }

end Snappy.ReadLength.ARM64
