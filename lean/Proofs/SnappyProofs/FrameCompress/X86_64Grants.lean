import SnappyProofs.FrameCompress.X86_64TraceHistory

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access AccessKind)

def WrittenRows (rows : List (List Access)) (address : Val) : Prop :=
  ∃ row ∈ rows, ∃ event ∈ row, event.kind = .write ∧ byteOf event address

def RowGrant (s : Invocation) (known : Val → Prop) (event : Access) : Prop :=
  ∀ a, byteOf event a →
    match event.kind with
    | .fetch => fetches s a
    | .write => writes s a
    | .read => borrowedReads s a ∨ (writes s a ∧ known a)

def Grants (s : Invocation) (known : Val → Prop) (rows : List (List Access)) : Prop :=
  ∀ previous row remaining, rows = previous ++ row :: remaining →
    ∀ event ∈ row, RowGrant s (fun address => known address ∨ WrittenRows previous address) event

theorem WrittenRows.append {left right : List (List Access)} {a : Val} :
    WrittenRows (left ++ right) a ↔ WrittenRows left a ∨ WrittenRows right a := by
  unfold WrittenRows
  simp only [List.mem_append]
  constructor
  · rintro ⟨row, member | member, rest⟩
    · exact .inl ⟨row, member, rest⟩
    · exact .inr ⟨row, member, rest⟩
  · rintro (⟨row, member, rest⟩ | ⟨row, member, rest⟩)
    · exact ⟨row, .inl member, rest⟩
    · exact ⟨row, .inr member, rest⟩

theorem RowGrant.mono {s : Invocation} {p q : Val → Prop} {event : Access}
    (grant : RowGrant s p event) (includes : ∀ a, p a → q a) : RowGrant s q event := by
  intro a lane
  have allowed := grant a lane
  cases kind : event.kind <;> simp only [kind] at allowed ⊢
  all_goals first | exact allowed | skip
  exact allowed.imp_right (fun ⟨owned, learned⟩ => ⟨owned, includes a learned⟩)

theorem Grants.mono {s : Invocation} {p q : Val → Prop} {rows : List (List Access)}
    (granted : Grants s p rows) (includes : ∀ a, p a → q a) : Grants s q rows := by
  intro previous row remaining shape event occurs
  exact (granted previous row remaining shape event occurs).mono (fun a => Or.imp_left (includes a))

theorem Grants.append {s : Invocation} {known : Val → Prop} {left right : List (List Access)}
    (first : Grants s known left)
    (second : Grants s (fun a => known a ∨ WrittenRows left a) right) :
    Grants s known (left ++ right) := by
  intro previous row remaining identity event occurs
  rcases List.append_eq_append_iff.mp identity.symm with ⟨extra, shapeL, shapeR⟩ | ⟨extra, shapeL, shapeR⟩
  · cases extra with
    | nil =>
      simp at shapeL shapeR
      subst left
      exact RowGrant.mono (second [] row remaining shapeR.symm event occurs)
        (fun _ h => h.elim id (by simp [WrittenRows]))
    | cons head tail =>
      have cell := List.cons.inj shapeR
      obtain ⟨rfl, _⟩ := cell
      exact first previous row tail (by rw [shapeL]) event occurs
  · exact RowGrant.mono (second extra row remaining shapeR event occurs) (fun a knownAfter => by
      rw [shapeL, WrittenRows.append]
      exact knownAfter.elim (fun h => h.imp_right Or.inl) (fun h => .inr (.inr h)))

theorem grants_footprint {s t : Invocation} {trace : List Observation}
    (actual : FunctionalCall s t trace)
    (safe : Grants s (fun _ => False) (trace.map Observation.accesses)) :
    footprint s t trace := by
  refine ⟨?_, actual.unchanged, actual.refused⟩
  intro previous row remaining shape event occurs address lane
  have mapped : trace.map Observation.accesses =
      previous.map Observation.accesses ++ row.accesses :: remaining.map Observation.accesses := by
    simp [shape]
  have allowed := safe _ _ _ mapped event occurs address lane
  cases kind : event.kind <;> simp only [kind] at allowed ⊢
  all_goals first | exact allowed | skip
  refine allowed.imp_right ?_
  rintro ⟨writable, never | ⟨past, seen, exactWrite⟩⟩
  · exact never.elim
  · obtain ⟨prior, occurs, rfl⟩ := List.mem_map.mp seen
    exact ⟨writable, prior, occurs, exactWrite⟩

end Snappy.FrameCompress.X86_64
