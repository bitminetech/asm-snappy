import SnappyProofs.CompressBlock.X86_64ReplayRun

namespace Snappy.CompressBlock.X86_64

open X86

private theorem readOperand_doesNotWrite (width : Size) (s : Cpu) (next : Val) (operand : Operand)
    (address : Val) (length : Nat) : .write address length ∉ readOperandAccess width s next operand := by
  cases operand <;> simp [readOperandAccess]

set_option maxRecDepth 32768 in
theorem Site.writes_exact {site : Site} {s t : Cpu} {addr : Val} (linked : site ∈ sites) :
    WrittenBytes (site.observation s t) addr ↔ publicStore site s addr ∨ privateStore site s addr := by
  have dataOnly (start : Val) (width : Nat) :
      .write start width ∈ site.observation s t ↔ .write start width ∈ site.dataAccesses s := by
    unfold Site.observation
    simp [List.mem_append]
  obtain ⟨scalar, _, _, encoded⟩ := linked_scalar linked
  unfold WrittenBytes publicStore privateStore
  simp only [dataOnly, Site.dataAccesses, ← encoded]
  cases scalar <;> simp [ScalarOp.encode, readOperand_doesNotWrite]
  all_goals
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, covered⟩
      exact covered
    · intro covered
      exact ⟨_, _, ⟨rfl, rfl⟩, covered⟩

inductive ScopedPrefix (base : Val) :
    (Val → Prop) → Cpu → Cpu → Nat → List Access → (Val → Prop) → Prop
  | done (known : Val → Prop) (s : Cpu) : ScopedPrefix base known s s 0 [] known
  | next {known future : Val → Prop} {s u t : Cpu} {site : Site} {n : Nat} {trace : List Access}
      (retired : Retirement base site s u) (nonret : site.instruction.op ≠ .ret)
      (reads : ReadablePublic known site s) (privateWrites : KeepsPrivate known site s)
      (rest : ScopedPrefix base (AvailableAfter known site s) u t n trace future) :
      ScopedPrefix base known s t (n + 1) (site.observation s u ++ trace) future

theorem ScopedPrefix.onePush {base : Val} {known r w : Val → Prop} {s t : Cpu} {site : Site}
    (done : Retirement base site s t) (size : Size) (value : Operand)
    (push : site.instruction.op = .push size value)
    (grant : DataTrace r w (site.observation s t))
    (apart : ∀ loc, w loc → ¬known loc)
    (noRead : ∀ loc, r loc → False) :
    ScopedPrefix base known s t 1 (site.observation s t) known := by
  have unchanged : AvailableAfter known site s = known := by
    funext addr
    apply propext
    unfold AvailableAfter publicStore
    rw [push]
    simp
  have reads : ReadablePublic known site s := full_scope_from_bounds grant (fun loc used => (noRead loc used).elim)
  have safe := private_scope_from_bounds grant apart
  have remaining : ScopedPrefix base (AvailableAfter known site s) t t 0 [] known := by
    rw [unchanged]
    exact ScopedPrefix.done _ _
  have nonreturn : site.instruction.op ≠ .ret := by rw [push]; intro impossible; cases impossible
  simpa only [Nat.zero_add, List.append_nil] using ScopedPrefix.next done nonreturn reads safe remaining

theorem ScopedPrefix.onePop {base : Val} {known : Val → Prop} {s t : Cpu} {site : Site}
    (done : Retirement base site s t) (size : Size) (destination : Operand)
    (pop : site.instruction.op = .pop size destination) :
    ScopedPrefix base known s t 1 (site.observation s t) known := by
  have unchanged : AvailableAfter known site s = known := by
    funext addr
    apply propext
    unfold AvailableAfter publicStore
    rw [pop]
    simp
  have reads : ReadablePublic known site s := by
    unfold ReadablePublic
    rw [pop]
    intro impossible
    cases impossible
  have safe : KeepsPrivate known site s := by
    unfold KeepsPrivate privateStore
    rw [pop]
    simp
  have remaining : ScopedPrefix base (AvailableAfter known site s) t t 0 [] known := by
    rw [unchanged]
    exact ScopedPrefix.done _ _
  have nonreturn : site.instruction.op ≠ .ret := by rw [pop]; intro impossible; cases impossible
  simpa only [Nat.zero_add, List.append_nil] using ScopedPrefix.next done nonreturn reads safe remaining

theorem ScopedPrefix.append {base : Val} {introKnown midKnown final : Val → Prop} {s u t : Cpu}
    {n m : Nat} {first second : List Access}
    (a : ScopedPrefix base introKnown s u n first midKnown)
    (b : ScopedPrefix base midKnown u t m second final) :
    ScopedPrefix base introKnown s t (n + m) (first ++ second) final := by
  induction a with
  | done => simpa using b
  | @next _ _ _ _ _ _ count _ head more scope safe tail ih =>
    rw [show count + 1 + m = count + m + 1 by omega, List.append_assoc]
    exact .next head more scope safe (ih b)

theorem ScopedPrefix.finish {base : Val} {introKnown midKnown final : Val → Prop} {s u t : Cpu}
    {n m : Nat} {first second : List Access}
    (a : ScopedPrefix base introKnown s u n first midKnown)
    (b : ScopedInvocation base midKnown u t m second final) :
    ScopedInvocation base introKnown s t (n + m) (first ++ second) final := by
  induction a with
  | done => simpa using b
  | @next _ _ _ _ _ _ count _ head more scope safe tail ih =>
    rw [show count + 1 + m = count + m + 1 by omega, List.append_assoc]
    exact .executed head more scope safe (ih b)

end Snappy.CompressBlock.X86_64
