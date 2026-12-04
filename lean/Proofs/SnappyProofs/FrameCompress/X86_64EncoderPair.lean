import SnappyProofs.FrameCompress.X86_64RawTrace

namespace Snappy.FrameCompress.X86_64
open X86

theorem LinkedPath.deterministic {base : Val} {s u v : Cpu} {a b : List Observation}
    (left : LinkedPath base s u a) (right : LinkedPath base s v b) (size : a.length = b.length) :
    u = v ∧ a = b := by
  induction left generalizing v b with
  | done _ =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | more => simp at size
  | more first _ recurse =>
    cases right with
    | done => simp at size
    | more second remaining =>
      obtain ⟨rfl, rfl⟩ := first.deterministic second
      obtain ⟨rfl, rfl⟩ := recurse remaining (Nat.succ.inj size)
      exact ⟨rfl, rfl⟩

theorem EncodedBlock.groups_eq {s : Invocation} {start finish : Cpu} {position length groups : Nat}
    {payload : ByteArray} {events : List Observation}
    (path : LinkedPath s.place.code start finish events)
    (result : EncodedBlock s start finish position length groups payload events) :
    ∃ raw, RawRuns (rawState s start start length groups) (rawState s start finish length groups) events.length raw ∧
      events = rawGroups raw [] := by
  obtain ⟨raw, _, _, _, scopedRun, _, _, _⟩ := result.measured
  obtain ⟨other, n, _⟩ := encoder_grouped scopedRun.run
  exact ⟨raw, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, scopedRun.run⟩, (path.deterministic other n.symm).2⟩

abbrev EncoderRelative : Prop :=
  ∀ {a b u v : Snappy.CompressBlock.X86_64.CallState} {n m} {first second}
    (_ : Snappy.CompressBlock.X86_64.OwnedEntry a) (_ : Snappy.CompressBlock.X86_64.OwnedEntry b)
    (_ : RawPublic a b) (_ : RawRuns a u n first) (_ : RawRuns b v m second),
    n = m ∧ first = second ∧ RawOutcome u v

theorem EncodedBlock.pair {s t : Invocation} {start finish a b : Cpu}
    {position length groups : Nat} {left right : ByteArray} {lt rt : List Observation}
    (relative : EncoderRelative) (e1 : Entry s) (e2 : Entry t)
    (layout1 : EncoderLayout s start position length groups) (layout2 : EncoderLayout t a position length groups)
    (agrees : RawPublic (rawState s start start length groups) (rawState t a a length groups))
    (run1 : LinkedPath s.place.code start finish lt) (run2 : LinkedPath t.place.code a b rt)
    (fact1 : EncodedBlock s start finish position length groups left lt)
    (fact2 : EncodedBlock t a b position length groups right rt) :
    lt = rt ∧ left.toList = right.toList := by
  obtain ⟨raw1, exec1, seen1⟩ := fact1.groups_eq run1
  obtain ⟨raw2, exec2, seen2⟩ := fact2.groups_eq run2
  obtain ⟨_, same, outcome⟩ := relative (layout1.owns e1) (layout2.owns e2) agrees exec1 exec2
  have fits1 := fact1.encoding.1
  have fits2 := fact2.encoding.1
  rw [chunk_size layout1.inputBound] at fits1
  rw [chunk_size layout2.inputBound] at fits2
  exact ⟨seen1.trans (same ▸ seen2.symm), encoder_outcome_bytes fact1 fact2 outcome
    fits1 fits2 layout1.chunkBound⟩

end Snappy.FrameCompress.X86_64
