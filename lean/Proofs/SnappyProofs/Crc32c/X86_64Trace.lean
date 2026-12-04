import SnappyProofs.Crc32c.X86_64Image

namespace Snappy.Crc32c.X86_64

open X86

structure Access where
  address : Val
  width : Nat
  deriving DecidableEq

structure Event where
  fetch : Access
  stack : Val
  reads : List Access
  writes : List Access
  deriving DecidableEq

def observed (s : Cpu) (site : Site) : Event :=
  let nr := s.rip + BitVec.ofNat 64 site.instruction.len
  let reads := match site.instruction.op with
    | .mov size _ (.mem address) => [⟨address.addr s nr, size.bytes⟩]
    | .movx _ _ size _ (.mem address) => [⟨address.addr s nr, size.bytes⟩]
    | .ret => [⟨s.regs.rsp, 8⟩]
    | _ => []
  let writes := match site.instruction.op with
    | .mov size (.mem address) _ => [⟨address.addr s nr, size.bytes⟩]
    | _ => []
  ⟨⟨s.rip, site.instruction.len⟩, s.regs.rsp, reads, writes⟩

def fetchedStep (base : Val) (s : Cpu) : Option (Site × Cpu) := do
  let site ← fetch base s
  pure (site, step site.instruction s)

inductive Prefix (base : Val) : List Event → Cpu → Cpu → Prop where
  | refl (s : Cpu) : Prefix base [] s s
  | next {s t u : Cpu} {site : Site} {trace : List Event} :
      site.instruction.op ≠ .ret → fetchedStep base s = some (site, t) →
      Prefix base trace t u → Prefix base (observed s site :: trace) s u

inductive Run (base : Val) : List Event → Cpu → Cpu → Prop where
  | last {s t : Cpu} {site : Site} : site.instruction.op = .ret →
      fetchedStep base s = some (site, t) → Run base [observed s site] s t
  | next {s t u : Cpu} {site : Site} {trace : List Event} :
      site.instruction.op ≠ .ret → fetchedStep base s = some (site, t) →
      Run base trace t u → Run base (observed s site :: trace) s u

theorem Prefix.join {base : Val} {s t u : Cpu} {left right : List Event}
    (head : Prefix base left s t) (tail : Prefix base right t u) :
    Prefix base (left ++ right) s u := by
  induction head with
  | refl => exact tail
  | next before step _ ih => exact .next before step (ih tail)

theorem Prefix.complete {base : Val} {s t u : Cpu} {left right : List Event}
    (head : Prefix base left s t) (tail : Run base right t u) :
    Run base (left ++ right) s u := by
  induction head with
  | refl => exact tail
  | next before step _ ih => exact .next before step (ih tail)

theorem Run.deterministic {base : Val} {s a b : Cpu} {left right : List Event}
    (first : Run base left s a) (second : Run base right s b) : a = b ∧ left = right := by
  induction first generalizing b right with
  | last atReturn step =>
    cases second with
    | last _ other =>
      cases Option.some.inj (step.symm.trans other)
      exact ⟨rfl, rfl⟩
    | next before other _ =>
      cases Option.some.inj (step.symm.trans other)
      exact False.elim (before atReturn)
  | next before step _ ih =>
    cases second with
    | last atReturn other =>
      cases Option.some.inj (step.symm.trans other)
      exact False.elim (before atReturn)
    | next _ other remaining =>
      cases Option.some.inj (step.symm.trans other)
      obtain ⟨finish, trace⟩ := ih remaining
      exact ⟨finish, congrArg (List.cons _) trace⟩

private theorem allSites :
    ∀ i : Fin sites.length, siteAt sites[i.val]!.offset = some sites[i.val]! ∧
      sites[i.val]!.offset < 2^64 := by
  decide +kernel

theorem retireAt {base : Val} {s : Cpu} (i : Fin sites.length)
    (loaded : ImageLoaded base s.mem) (atPC : s.rip = base + BitVec.ofNat 64 sites[i.val]!.offset) :
    fetchedStep base s = some (sites[i.val]!, step sites[i.val]!.instruction s) := by
  have fetched := fetched_at (allSites i).1 loaded atPC (allSites i).2
  simp [fetchedStep, fetched]

end Snappy.Crc32c.X86_64
