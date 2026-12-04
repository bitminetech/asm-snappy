import SnappyProofs.FrameCompress.X86_64LinkedPath

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access AccessKind)

theorem Retired.nextPC {base : Val} {s t : Cpu} {row : Observation}
    (one : Retired base s t row) : row.nextPC = t.rip := by cases one <;> rfl

theorem Retired.fetch_record {base : Val} {s t : Cpu} {row : Observation}
    (one : Retired base s t row) :
    ∃ width tail, row.accesses = ⟨.fetch, s.rip, width⟩ :: tail := by
  cases one with
  | wrapper actual =>
    obtain ⟨site, _, _, _, _, rfl⟩ := actual.actual
    exact ⟨site.bytes.length, _, rfl⟩
  | checksum _ _ _ => exact ⟨_, _, rfl⟩
  | encoder actual => exact ⟨_, _, rfl⟩

theorem LinkedPath.leading {base : Val} {s t : Cpu} {head : Observation} {tail : List Observation}
    (path : LinkedPath base s t (head :: tail)) :
    ∃ width suffix, head.accesses = ⟨.fetch, s.rip, width⟩ :: suffix := by
  cases path with
  | more first _ => exact first.fetch_record

theorem LinkedPath.same_with_accesses {base : Val} {s t u v : Cpu} {l r : List Observation}
    (left : LinkedPath base s t l) (right : LinkedPath base u v r)
    (result : t.rip = v.rip)
    (observed : l.map Observation.accesses = r.map Observation.accesses) :
    l = r := by
  induction left generalizing u v r with
  | done _ =>
    cases right with
    | done => rfl
    | more => simp at observed
  | @more before mid seen after rest step tail ih =>
    cases right with
    | done => simp at observed
    | @more before' mid' seen' after' rest' step' tail' =>
      obtain ⟨head, suffix⟩ := List.cons.inj (by simpa only [List.map_cons] using observed)
      have same := ih tail' result suffix
      cases same
      have next : mid.rip = mid'.rip := by
        cases tail with
        | done =>
          cases tail'
          exact result
        | more first next =>
          obtain ⟨width, more, fetch⟩ := (LinkedPath.more first next).leading
          obtain ⟨width', more', fetch'⟩ := tail'.leading
          exact congrArg Access.address ((List.cons.inj (fetch.symm.trans fetch')).1)
      have together : seen = seen' := by
        cases seen
        cases seen'
        simp only [Observation.mk.injEq]
        exact ⟨head, step.nextPC.trans (next.trans step'.nextPC.symm)⟩
      rw [together]

end Snappy.FrameCompress.X86_64
