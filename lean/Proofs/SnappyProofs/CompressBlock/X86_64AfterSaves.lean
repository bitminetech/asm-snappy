import SnappyProofs.CompressBlock.X86_64ScopedPrefix

namespace Snappy.CompressBlock.X86_64

open X86

def HasPushed : Op → Bool
  | .push _ _ => true
  | _ => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem linked_past_saves : sites.all (fun site =>
    if 10 ≤ site.offset then !HasPushed site.instruction.op &&
      (successors site).all (fun next => decide (10 ≤ next ∧ next < 864))
    else true) = true := by
  decide +kernel

def PastSaves (base : Val) (s : Cpu) : Prop :=
  ∃ offset, 10 ≤ offset ∧ offset < 864 ∧ s.rip = base + BitVec.ofNat 64 offset

private theorem Retirement.offset_past {base : Val} {s t : Cpu} {site : Site}
    (retired : Retirement base site s t) (past : PastSaves base s) : 10 ≤ site.offset := by
  obtain ⟨offset, floor, inside, pc⟩ := past
  have siteFit := siteBound retired.linked
  have sameOffset := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp (pc.symm.trans retired.pc_at_site))
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : site.offset < 2 ^ 64)] at sameOffset
  exact sameOffset ▸ floor

theorem Retirement.no_push {base : Val} {s t : Cpu} {site : Site}
    (retired : Retirement base site s t) (past : PastSaves base s) :
    ∀ size src, site.instruction.op ≠ .push size src := by
  have proof := List.all_eq_true.mp linked_past_saves site retired.linked
  rw [ite_eq_left (retired.offset_past past)] at proof
  have no := (Bool.and_eq_true_iff.mp proof).1
  intro size src conflict
  rw [conflict] at no
  cases no

theorem Retirement.past_stable {base : Val} {s t : Cpu} {site : Site}
    (retired : Retirement base site s t) (past : PastSaves base s) (nonreturn : site.instruction.op ≠ .ret) :
    PastSaves base t := by
  obtain ⟨next, connected, position⟩ := retired.successor nonreturn
  have proof := List.all_eq_true.mp linked_past_saves site retired.linked
  rw [ite_eq_left (retired.offset_past past)] at proof
  obtain ⟨low, fit⟩ := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp proof).2 next connected)
  exact ⟨next, low, fit, position⟩

def KnownAfter (known : Val → Prop) (trace : List Access) (address : Val) : Prop :=
  known address ∨ WrittenBytes trace address

theorem KnownAfter.append {known : Val → Prop} {first suffix : List Access} :
    KnownAfter (KnownAfter known first) suffix = KnownAfter known (first ++ suffix) := by
  funext address
  apply propext
  unfold KnownAfter
  rw [WrittenBytes.append, or_assoc]

theorem AvailableAfter.pastSaves {base : Val} {known : Val → Prop} {site : Site} {s t : Cpu}
    (retired : Retirement base site s t) (past : PastSaves base s) :
    AvailableAfter known site s = KnownAfter known (site.observation s t) := by
  funext address
  apply propext
  have never : ¬privateStore site s address := keeps_private_without_push (known := fun _ => True) (retired.no_push past) address trivial
  unfold AvailableAfter KnownAfter
  rw [Site.writes_exact retired.linked, or_iff_left never]

theorem Prefix.scope_past_saves {base : Val} {known read write : Val → Prop} {s t : Cpu} {n : Nat}
    {trace : List Access} (exec : Prefix base s t n trace) (past : PastSaves base s)
    (bounded : DataTrace read write trace) (has : ∀ addr, read addr → known addr) :
    ScopedPrefix base known s t n trace (KnownAfter known trace) := by
  induction exec generalizing known with
  | done current =>
    have same : KnownAfter known [] = known := by
      funext addr
      apply propext
      simp [KnownAfter, WrittenBytes]
    rw [same]
    exact .done known current
  | @next s mid t site n trace first more rest ih =>
    have head : DataTrace read write (site.observation s mid) :=
      fun access found => bounded access (List.mem_append_left _ found)
    have tail : DataTrace read write trace :=
      fun access found => bounded access (List.mem_append_right _ found)
    have safe : KeepsPrivate known site s := keeps_private_without_push (first.no_push past)
    have following := ih (known := AvailableAfter known site s) (first.past_stable past more) tail
      (fun loc allowed => .inl (has loc allowed))
    have finalKnown : KnownAfter (AvailableAfter known site s) trace =
        KnownAfter known (site.observation s mid ++ trace) := by
      rw [AvailableAfter.pastSaves first past, KnownAfter.append]
    rw [finalKnown] at following
    exact .next first more (full_scope_from_bounds head has) safe following

theorem Invocation.scope_past_saves {base : Val} {known : Val → Prop} {s t : Cpu} {n : Nat}
    {trace : List Access} (exec : Invocation base s t n trace) (past : PastSaves base s)
    (allows : ∀ {site start finish}, Retirement base site start finish →
      List.Sublist (site.observation start finish) trace → ReadablePublic known site start) :
    ScopedInvocation base known s t n trace (KnownAfter known trace) := by
  induction exec generalizing known with
  | returned last ret =>
    rw [← AvailableAfter.pastSaves last past]
    exact .returned last ret (allows last (List.Sublist.refl _)) (keeps_private_without_push (last.no_push past))
  | @executed s mid t site n trace first more rest ih =>
    have nextAllows {following a b} (retired : Retirement base following a b)
        (member : List.Sublist (following.observation a b) trace) :
        ReadablePublic (AvailableAfter known site s) following a := by
      intro away start width access i lane
      have included := member.trans (List.sublist_append_right (site.observation s mid) trace)
      exact .inl (allows retired included away start width access i lane)
    have following := ih (known := AvailableAfter known site s) (first.past_stable past more) nextAllows
    have finalKnown : KnownAfter (AvailableAfter known site s) trace =
        KnownAfter known (site.observation s mid ++ trace) := by
      rw [AvailableAfter.pastSaves first past, KnownAfter.append]
    rw [finalKnown] at following
    exact .executed first more (allows first (List.sublist_append_left _ _))
      (keeps_private_without_push (first.no_push past)) following

end Snappy.CompressBlock.X86_64
