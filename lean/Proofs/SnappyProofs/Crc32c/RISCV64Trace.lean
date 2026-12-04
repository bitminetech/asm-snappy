import SnappyProofs.Crc32c.RISCV64Replay

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

structure Event where
  pc : Addr
  fetch : List (Addr × Nat)
  reads : List (Addr × Nat)
  writes : List (Addr × Nat)

def siteEvent (base : Addr) (site : Site) (reads writes : List (Addr × Nat) := []) : Event :=
  let pc := base + BitVec.ofNat 64 site.offset
  ⟨pc, fetchGranules pc site.encoding, reads, writes⟩

def observed (base : Addr) (m : RegisterMachine) (site : Site) : Event :=
  let reg (r : Reg) := (readGpr m r).getD 0
  let reads :=
    if site.offset = 0 then [(reg 10, 8)]
    else if site.offset = 2 then [(reg 10 + 8#64, 8)]
    else if site.offset = 26 then [(reg 12, 1)]
    else if site.offset = 44 then [(reg 5, 4)]
    else []
  let writes := if site.offset = 90 then [(reg 11, 8)] else []
  siteEvent base site reads writes

def events (base : Addr) (m : RegisterMachine) : List Site → List Event
  | [] => []
  | site :: rest =>
    match retireFetched.run m with
    | .ok (some _) after => observed base m site :: events base after rest
    | _ => []

theorem events_step {base : Addr} {m after : RegisterMachine} {site : Site} {rest : List Site}
    (retires : retireFetched.run m = .ok (some site.instruction) after) :
    events base m (site :: rest) = observed base m site :: events base after rest := by
  change (match retireFetched.run m with
    | .ok (some _) next => observed base m site :: events base next rest
    | _ => []) = _
  rw [retires]

theorem events_append {base : Addr} {m intermediate : RegisterMachine} {left : List Site}
    (run : FetchedRun base m left intermediate) (right : List Site) :
    events base m (left ++ right) = events base m left ++ events base intermediate right := by
  induction left generalizing m with
  | nil =>
    change m = intermediate at run
    subst intermediate
    rfl
  | cons site left ih =>
    obtain ⟨next, _, retires, rest⟩ := run
    simp only [List.cons_append, events_step retires, ih rest]

theorem events_one {base : Addr} {m after : RegisterMachine} {site : Site}
    (run : FetchedRun base m [site] after) :
    events base m [site] = [observed base m site] := by
  obtain ⟨next, _, retires, _⟩ := run
  rw [events_step retires]
  rfl

def RegisterOnly (site : Site) : Prop :=
  site.offset ≠ 0 ∧ site.offset ≠ 2 ∧ site.offset ≠ 26 ∧ site.offset ≠ 44 ∧ site.offset ≠ 90

instance (site : Site) : Decidable (RegisterOnly site) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem registerOnly_all {path : List Site}
    (each : ∀ i : Fin path.length, RegisterOnly path[i.val]) :
    ∀ site ∈ path, RegisterOnly site := by
  intro site member
  obtain ⟨i, bound, equal⟩ := List.getElem_of_mem member
  exact equal ▸ each ⟨i, bound⟩

theorem observed_registerOnly (base : Addr) (m : RegisterMachine) (site : Site)
    (only : RegisterOnly site) : observed base m site = siteEvent base site := by
  obtain ⟨head, count, byte, lookup, result⟩ := only
  simp only [observed, head, count, byte, lookup, result, ite_false]

theorem events_registerOnly {base : Addr} {m after : RegisterMachine} {path : List Site}
    (run : FetchedRun base m path after) (only : ∀ site ∈ path, RegisterOnly site) :
    events base m path = path.map (siteEvent base ·) := by
  induction path generalizing m with
  | nil => rfl
  | cons site rest ih =>
    obtain ⟨next, _, retires, remaining⟩ := run
    rw [events_step retires, observed_registerOnly base m site (only site List.mem_cons_self),
      ih remaining (fun row found => only row (List.mem_cons_of_mem site found))]
    rfl

end Snappy.Crc32c.RISCV64
