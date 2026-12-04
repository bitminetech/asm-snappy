import SnappyProofs.CompressBlock.X86_64AfterSaves

namespace Snappy.CompressBlock.X86_64

open X86

/-- The bytes of every read belong to caller-published data or to an earlier
write in this invocation. Each observation advances the initialized set. -/
inductive ReadHistory : (Val → Prop) → List Access → Prop where
  | nil (known : Val → Prop) : ReadHistory known []
  | next {known : Val → Prop} {event : Access} {rest : List Access} :
      event.dataAllowed known (fun _ => True) →
      ReadHistory (KnownAfter known [event]) rest → ReadHistory known (event :: rest)

theorem ReadHistory.widen {known larger : Val → Prop} {trace : List Access}
    (history : ReadHistory known trace) (included : ∀ a, known a → larger a) :
    ReadHistory larger trace := by
  induction history generalizing larger with
  | nil => exact .nil _
  | @next known event rest permitted history ih =>
    have allowed : event.dataAllowed larger (fun _ => True) :=
      (DataTrace.single permitted).weaken included (fun _ _ => trivial) _ (by simp)
    exact .next allowed (ih (fun _ present => present.imp (included _) id))

theorem ReadHistory.from_bounds {known grant write : Val → Prop} {trace : List Access}
    (safe : DataTrace grant write trace) (readable : ∀ a, grant a → known a) :
    ReadHistory known trace := by
  induction trace with
  | nil => exact .nil _
  | cons first rest ih =>
    have grants := safe.weaken readable (fun _ _ => trivial)
    exact .next (grants _ (by simp))
      ((ih (fun access member => safe access (List.mem_cons_of_mem _ member))).widen (fun _ had => .inl had))

theorem ReadHistory.append {known : Val → Prop} {first rest : List Access}
    (opening : ReadHistory known first) (suffix : ReadHistory (KnownAfter known first) rest) :
    ReadHistory known (first ++ rest) := by
  induction opening with
  | nil initial =>
    have identity : KnownAfter initial [] = initial := by
      funext a
      simp [KnownAfter, WrittenBytes]
    rw [identity] at suffix
    exact suffix
  | @next known e first ready _ ih =>
    have next := suffix
    rw [show e :: first = [e] ++ first by rfl, ← KnownAfter.append] at next
    exact .next ready (ih next)

end Snappy.CompressBlock.X86_64
