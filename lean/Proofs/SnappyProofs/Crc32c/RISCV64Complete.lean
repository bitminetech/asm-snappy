import SnappyProofs.Crc32c.RISCV64Call

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

def KnownSites (path : List Site) : Prop := ∀ site ∈ path, site ∈ sites

def EndsAtReturn : List Site → Prop
  | [] => False
  | site :: rest => if site.offset = 96 then rest.isEmpty = true else EndsAtReturn rest

structure Complete (base : Addr) (m after : RegisterMachine) (path : List Site) : Prop where
  actual : FetchedRun base m path after
  known : KnownSites path
  last : EndsAtReturn path

private theorem known_append {left right : List Site} (a : KnownSites left) (b : KnownSites right) :
    KnownSites (left ++ right) := by
  intro site member
  exact (List.mem_append.mp member).elim (a site) (b site)

private theorem loop_known (n : Nat) : KnownSites (loopSites n) := by
  have guard : KnownSites [slot ⟨8, by decide⟩] := by
    intro site member
    have same := List.mem_singleton.mp member
    rw [same]
    exact slot_mem _
  have body : KnownSites bodySites := fun _ member =>
    List.mem_of_mem_drop (List.mem_of_mem_take member)
  induction n with
  | zero => exact guard
  | succ n ih => exact known_append (known_append guard body) ih

private theorem pre_return {head tail : List Site} (before : ∀ site ∈ head, site.offset ≠ 96)
    (finishes : EndsAtReturn tail) : EndsAtReturn (head ++ tail) := by
  induction head with
  | nil => exact finishes
  | cons site rest ih =>
    change EndsAtReturn (site :: (rest ++ tail))
    simp only [EndsAtReturn, before site List.mem_cons_self, ite_false]
    exact ih (fun row member => before row (List.mem_cons_of_mem _ member))

private theorem loop_before_return (n : Nat) : ∀ site ∈ loopSites n, site.offset ≠ 96 := by
  have guard : ∀ site ∈ [slot ⟨8, by decide⟩], site.offset ≠ 96 := by
    intro site member
    have same := List.mem_singleton.mp member
    rw [same]
    decide +kernel
  have body : ∀ site ∈ bodySites, site.offset ≠ 96 := by
    have closed : ∀ i : Fin bodySites.length, bodySites[i.val].offset ≠ 96 := by decide +kernel
    intro site member
    obtain ⟨i, bound, equal⟩ := List.getElem_of_mem member
    exact equal ▸ closed ⟨i, bound⟩
  induction n with
  | zero => exact guard
  | succ n ih =>
    intro site member
    simp only [loopSites, List.mem_append] at member
    rcases member with (test | step) | rest
    · exact guard site test
    · exact body site step
    · exact ih site rest

theorem complete_linked {base : Addr} {m after : RegisterMachine} {n : Nat}
    (run : FetchedRun base m (linkedSites n) after) : Complete base m after (linkedSites n) := by
  refine ⟨run, ?_, ?_⟩
  · exact known_append (fun _ member => List.mem_of_mem_take member)
      (known_append (loop_known n) (fun _ member => List.mem_of_mem_drop member))
  · apply pre_return
    · have closed : ∀ i : Fin setupPath.length, setupPath[i.val].offset ≠ 96 := by decide +kernel
      intro site member
      obtain ⟨i, bound, equal⟩ := List.getElem_of_mem member
      exact equal ▸ closed ⟨i, bound⟩
    · apply pre_return (loop_before_return n)
      simp [EndsAtReturn, suffixSites, sites, Site.offset]

private theorem offset_unique {left right : Site}
    (l : left ∈ sites) (r : right ∈ sites) (same : left.offset = right.offset) : left = right := by
  obtain ⟨i, hi, il⟩ := List.getElem_of_mem l
  obtain ⟨j, hj, jr⟩ := List.getElem_of_mem r
  have unique : (sites.map Site.offset).Nodup := by decide +kernel
  have hi' : i < (sites.map Site.offset).length := by simpa only [List.length_map] using hi
  have hj' : j < (sites.map Site.offset).length := by simpa only [List.length_map] using hj
  have indexed : (sites.map Site.offset)[i]'hi' = (sites.map Site.offset)[j]'hj' := by
    rw [List.getElem_map, List.getElem_map, il, jr, same]
  have equal := unique.eq_of_getElem_eq hi' hj' indexed
  subst j
  exact il.symm.trans jr

private theorem offset_small {site : Site} (registered : site ∈ sites) : site.offset < 2^64 := by
  have closed : ∀ i : Fin sites.length, sites[i.val].offset < 2^64 := by decide +kernel
  obtain ⟨i, bound, equal⟩ := List.getElem_of_mem registered
  exact equal ▸ closed ⟨i, bound⟩

theorem Complete.deterministic {base : Addr} {m a b : RegisterMachine} {left right : List Site}
    (first : Complete base m a left) (second : Complete base m b right) :
    a = b ∧ left = right := by
  induction left generalizing m right with
  | nil => exact False.elim first.last
  | cons l left ih =>
    cases right with
    | nil => exact False.elim second.last
    | cons r right =>
      obtain ⟨aNext, aPC, aStep, aRest⟩ := first.actual
      obtain ⟨bNext, bPC, bStep, bRest⟩ := second.actual
      have leftSite := first.known l List.mem_cons_self
      have rightSite := second.known r List.mem_cons_self
      have addresses := Option.some.inj (aPC.symm.trans bPC)
      have offsets := (BitVec.add_right_inj base).mp addresses
      have numbers := congrArg BitVec.toNat offsets
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (offset_small leftSite),
        Nat.mod_eq_of_lt (offset_small rightSite)] at numbers
      have equal := offset_unique leftSite rightSite numbers
      subst r
      have machine := (EStateM.Result.ok.inj (aStep.symm.trans bStep)).2
      subst bNext
      by_cases ret : l.offset = 96
      · have emptyLeft : left.isEmpty = true := by simpa only [EndsAtReturn, ret, ite_true] using first.last
        have emptyRight : right.isEmpty = true := by simpa only [EndsAtReturn, ret, ite_true] using second.last
        have lNil := List.nil_of_isEmpty emptyLeft
        have rNil := List.nil_of_isEmpty emptyRight
        subst left
        subst right
        exact ⟨(show aNext = a from aRest).symm.trans (show aNext = b from bRest), rfl⟩
      · have firstTail : Complete base aNext a left :=
          ⟨aRest, fun site member => first.known site (List.mem_cons_of_mem _ member),
            by simpa only [EndsAtReturn, ret, ite_false] using first.last⟩
        have secondTail : Complete base aNext b right :=
          ⟨bRest, fun site member => second.known site (List.mem_cons_of_mem _ member),
            by simpa only [EndsAtReturn, ret, ite_false] using second.last⟩
        obtain ⟨finished, routes⟩ := ih firstTail secondTail
        exact ⟨finished, congrArg (l :: ·) routes⟩

end Snappy.Crc32c.RISCV64
