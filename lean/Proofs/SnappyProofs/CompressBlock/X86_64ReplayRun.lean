import SnappyProofs.CompressBlock.X86_64PublicReplay

namespace Snappy.CompressBlock.X86_64

open X86

/-- Every public read is defined by caller-visible storage or an earlier
public store. The six saved register values remain outside this scope. -/
inductive ScopedInvocation (base : Val) :
    (Val → Prop) → Cpu → Cpu → Nat → List Access → (Val → Prop) → Prop
  | returned {known : Val → Prop} {s t : Cpu} {site : Site}
      (last : Retirement base site s t) (ret : site.instruction.op = .ret)
      (reads : ReadablePublic known site s) (privateWrites : KeepsPrivate known site s) :
      ScopedInvocation base known s t 1 (site.observation s t) (AvailableAfter known site s)
  | executed {known finalKnown : Val → Prop} {s mid t : Cpu} {site : Site} {n : Nat} {trace : List Access}
      (first : Retirement base site s mid) (more : site.instruction.op ≠ .ret)
      (reads : ReadablePublic known site s) (privateWrites : KeepsPrivate known site s)
      (rest : ScopedInvocation base (AvailableAfter known site s) mid t n trace finalKnown) :
      ScopedInvocation base known s t (n + 1) (site.observation s mid ++ trace) finalKnown

theorem ScopedInvocation.first {base : Val} {known finalKnown : Val → Prop} {s t : Cpu} {n : Nat} {trace : List Access}
    (run : ScopedInvocation base known s t n trace finalKnown) :
    ∃ u site, Retirement base site s u := by
  cases run with
  | returned last _ _ _ => exact ⟨_, _, last⟩
  | executed first _ _ _ _ => exact ⟨_, _, first⟩

theorem ScopedInvocation.run {base : Val} {known finalKnown : Val → Prop} {s t : Cpu} {n : Nat} {trace : List Access}
    (run : ScopedInvocation base known s t n trace finalKnown) : Invocation base s t n trace := by
  induction run with
  | returned last ret _ _ => exact .returned last ret
  | executed first more _ _ _ ih => exact .executed first more ih

/-- Replay the observed instruction steps on a second callable state.
The retained register/flag view is selected by the linked CFG. -/
theorem ScopedInvocation.replay {base : Val} {known finalKnown : Val → Prop} {s t : Cpu} {n : Nat} {trace : List Access}
    (run : ScopedInvocation base known s t n trace finalKnown) {peer peerFinal : Cpu} {m : Nat} {seen : List Access}
    (other : Invocation base peer peerFinal m seen) (pc : s.rip = peer.rip)
    (initial : ∀ {first mid}, Retirement base first s mid → CurrentPublic first s peer)
    (memory : AgreeCells known s.mem peer.mem) :
    n = m ∧ trace = seen ∧ t.regs.rax = peerFinal.regs.rax ∧ AgreeCells finalKnown t.mem peerFinal.mem := by
  induction run generalizing peer peerFinal m seen with
  | returned last ret reads privateWrites =>
    cases other with
    | returned otherRet _ =>
      have same := last.same_site otherRet pc
      cases same
      have ⟨paired, status⟩ := last.paired_return otherRet pc (initial last) memory reads privateWrites ret
      exact ⟨rfl, paired.observations, status, paired.agreement⟩
    | executed otherHead notRet _ =>
      have same := last.same_site otherHead pc
      cases same
      exact (notRet ret).elim
  | executed first more reads privateWrites rest ih =>
    cases other with
    | returned last ret =>
      have same := first.same_site last pc
      cases same
      exact (more ret).elim
    | executed otherHead _ otherRest =>
      have same := first.same_site otherHead pc
      cases same
      obtain ⟨next, following, nextRetired⟩ := rest.first
      have follows := first.next_offset nextRetired more
      obtain ⟨paired, after⟩ := first.paired_next otherHead (following := following) pc
        (initial first) memory reads privateWrites follows
      have ⟨counts, sameTrace, status, final⟩ := ih otherRest paired.pc (fun progressed => by
        have ⟨rfl, _⟩ := nextRetired.deterministic progressed
        exact after) paired.agreement
      exact ⟨congrArg (· + 1) counts, by rw [paired.observations, sameTrace], status, final⟩

end Snappy.CompressBlock.X86_64
