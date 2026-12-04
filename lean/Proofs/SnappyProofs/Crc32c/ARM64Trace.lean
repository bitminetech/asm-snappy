import SnappyProofs.Crc32c.ARM64Image

namespace Snappy.Crc32c.ARM64

open Arm64

abbrev Addr := BitVec 64

structure Access where
  addr : Addr
  size : Nat
  deriving DecidableEq

structure Event where
  pc : Addr
  sp : Addr
  reads : List Access
  writes : List Access
  deriving DecidableEq

/-- The explicit data traffic at a CRC site, in addition to its four-byte instruction fetch. -/
def observed (base : Addr) (s : State) : Event :=
  let reads :=
    if s.pc = base then
      [⟨s.readReg64 .x0, 8⟩, ⟨s.readReg64 .x0 + 8#64, 8⟩]
    else if s.pc = base + 24#64 then [⟨s.readReg64 .x2, 1⟩]
    else if s.pc = base + 36#64 then [⟨s.readReg64 .x4 + (s.readReg64 .x6 <<< 2), 4⟩]
    else []
  let writes := if s.pc = base + 68#64 then [⟨s.readReg64 .x1, 8⟩] else []
  ⟨s.pc, s.sp, reads, writes⟩

def site (base offset sp : Addr) (reads writes : List Access := []) : Event :=
  ⟨base + offset, sp, reads, writes⟩

private theorem offset_eq (base left right : Addr) :
    base + left = base + right ↔ left = right := by
  constructor
  · intro same
    have canceled := congrArg (fun x : Addr => x - base) same
    simpa only [BitVec.add_comm base, BitVec.add_sub_cancel] using canceled
  · intro same
    rw [same]

theorem observed_at {base offset : Addr} {s : State} (pc : s.pc = base + offset) :
    observed base s = site base offset s.sp
      (if offset = 0#64 then [⟨s.readReg64 .x0, 8⟩, ⟨s.readReg64 .x0 + 8#64, 8⟩]
       else if offset = 24#64 then [⟨s.readReg64 .x2, 1⟩]
       else if offset = 36#64 then [⟨s.readReg64 .x4 + (s.readReg64 .x6 <<< 2), 4⟩]
       else [])
      (if offset = 68#64 then [⟨s.readReg64 .x1, 8⟩] else []) := by
  unfold observed site
  rw [pc]
  have entry : base + offset = base ↔ offset = 0#64 := by
    simpa only [BitVec.add_zero] using offset_eq base offset 0#64
  simp only [entry, offset_eq]

def returnSite (base : Addr) : Addr := base + 76#64

/-- Any sequence of actual architectural transitions before the return instruction. -/
inductive Prefix (base : Addr) : List Event → State → State → Prop where
  | refl (s : State) : Prefix base [] s s
  | next {s t u : State} {trace : List Event} :
      s.pc ≠ returnSite base → Step (program base) s t → Prefix base trace t u →
      Prefix base (observed base s :: trace) s u

/-- A complete path terminates after its first retirement at the return site. -/
inductive Run (base : Addr) : List Event → State → State → Prop where
  | last {s t : State} : s.pc = returnSite base → Step (program base) s t →
      Run base [observed base s] s t
  | next {s t u : State} {trace : List Event} :
      s.pc ≠ returnSite base → Step (program base) s t → Run base trace t u →
      Run base (observed base s :: trace) s u

theorem Prefix.join {base : Addr} {s t u : State} {head tail : List Event}
    (left : Prefix base head s t) (right : Prefix base tail t u) :
    Prefix base (head ++ tail) s u := by
  induction left with
  | refl => exact right
  | next before step _ ih => exact .next before step (ih right)

theorem Prefix.complete {base : Addr} {s t u : State} {head tail : List Event}
    (left : Prefix base head s t) (right : Run base tail t u) :
    Run base (head ++ tail) s u := by
  induction left with
  | refl => exact right
  | next before step _ ih => exact .next before step (ih right)

theorem Prefix.machine {base : Addr} {s t : State} {trace : List Event}
    (path : Prefix base trace s t) : Steps (program base) s t := by
  induction path with
  | refl => exact .refl _
  | next _ step _ ih => exact .step step ih

private theorem no_hooks (base pc : Addr) : (program base).externAt? pc = none := rfl

theorem step_deterministic (base : Addr) {initial left right : State}
    (first : Step (program base) initial left) (second : Step (program base) initial right) :
    left = right := by
  cases first <;> cases second <;> simp_all [no_hooks]

theorem Run.deterministic {base : Addr} {s a b : State} {left right : List Event}
    (first : Run base left s a) (second : Run base right s b) : a = b ∧ left = right := by
  induction first generalizing b right with
  | last atReturn step =>
    cases second with
    | last _ other => exact ⟨step_deterministic base step other, rfl⟩
    | next before _ _ => exact False.elim (before atReturn)
  | next before step _ ih =>
    cases second with
    | last atReturn _ => exact False.elim (before atReturn)
    | next _ other remaining =>
      have same := step_deterministic base step other
      cases same
      obtain ⟨finish, trace⟩ := ih remaining
      exact ⟨finish, congrArg (List.cons _) trace⟩

theorem beforeReturn {base : Addr} {offset : Nat} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (neq : offset % 2^64 ≠ 76) :
    s.pc ≠ returnSite base := by
  intro atReturn
  rw [pc, returnSite] at atReturn
  have equal := congrArg (fun x : Addr => x - base) atReturn
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel] at equal
  exact neq (congrArg BitVec.toNat equal)

end Snappy.Crc32c.ARM64
