import SnappyProofs.FrameCompress.X86_64Run

namespace Snappy.FrameCompress.X86_64

open X86

inductive LinkedPath (base : Val) : Cpu → Cpu → List Observation → Prop where
  | done (s : Cpu) : LinkedPath base s s []
  | more (step : Retired base before mid seen) (rest : LinkedPath base mid after tail) :
      LinkedPath base before after (seen :: tail)

theorem LinkedPath.append {base : Val} {s m t : Cpu} {left right : List Observation}
    (a : LinkedPath base s m left) (b : LinkedPath base m t right) :
    LinkedPath base s t (left ++ right) := by
  induction a with
  | done => exact b
  | more step _ ih => exact .more step (ih b)

theorem LocalPath.linked {base : Val} {s t : Cpu} {events}
    (path : LocalPath base s t events) :
    ∃ observations, LinkedPath base s t observations ∧ observations.map Observation.accesses = events := by
  induction path with
  | done => exact ⟨[], .done _, rfl⟩
  | more head _ ih =>
    obtain ⟨observations, steps, reads⟩ := ih
    exact ⟨_ :: observations, .more (.wrapper head) steps, congrArg (List.cons _) reads⟩

private theorem crc_live_of_step {base : Val} {a b : Cpu} {site}
    (fetched : Snappy.Crc32c.X86_64.fetchedStep (crcBase base) a = some (site, b))
    (live : b.ms = none) : a.ms = none := by
  unfold Snappy.Crc32c.X86_64.fetchedStep at fetched
  cases known : Snappy.Crc32c.X86_64.fetch (crcBase base) a with
  | none => simp [known, Bind.bind] at fetched
  | some row =>
    simp only [known, Bind.bind, Option.bind_some, Pure.pure, Option.some.injEq, Prod.mk.injEq] at fetched
    obtain ⟨rfl, rfl⟩ := fetched
    cases stopped : a.ms
    · rfl
    · simp [step, Cpu.stopped, stopped] at live

theorem checksum_linked {base : Val} {s t : Cpu} {events}
    (path : Snappy.Crc32c.X86_64.Run (crcBase base) events s t) (live : t.ms = none) :
    ∃ observations, LinkedPath base s t observations ∧ s.ms = none ∧
      observations.map Observation.accesses = events.map checksumAccesses := by
  induction path with
  | last _ fetch =>
    have running := crc_live_of_step fetch live
    exact ⟨[_], .more (.checksum fetch running live) (.done _), running, rfl⟩
  | next _ fetch _ ih =>
    obtain ⟨observations, steps, running, reads⟩ := ih live
    have start := crc_live_of_step fetch running
    exact ⟨_ :: observations, .more (.checksum fetch start running) steps, start,
      congrArg (List.cons _) reads⟩

theorem encoder_linked {base : Val} {s t : Cpu} {n : Nat} {events}
    (path : Snappy.CompressBlock.X86_64.Invocation (blockBase base) s t n events) :
    ∃ observations, LinkedPath base s t observations ∧ observations.length = n ∧
      observations.flatMap Observation.accesses = encoderAccesses events := by
  induction path with
  | returned last ret =>
    exact ⟨[_], .more (.encoder last) (.done _), rfl, by simp⟩
  | executed head _ _ ih =>
    obtain ⟨observations, steps, count, events⟩ := ih
    refine ⟨_ :: observations, .more (.encoder head) steps, by simp [count], ?_⟩
    simp [encoderAccesses, events]

theorem LinkedPath.complete {s : Invocation} {start finish : Cpu} {events : List Observation}
    (entry : Entry s) (path : LinkedPath s.place.code start finish events)
    (pending : start.rip ≠ s.place.caller) (returned : finish.rip = s.place.caller) :
    CompleteTrace s.place.code s.place.caller start finish events.length events := by
  induction path with
  | done => exact (pending returned).elim
  | more head tail ih =>
    cases tail with
    | done => exact .returned returned head
    | more next rest =>
      have after := next.pc_region (p := s.place) (ram := s.ram)
      obtain ⟨area, member, seen⟩ := after
      have notHere : _ ≠ s.place.caller := fun equal => entry.outsideReturn area member (equal ▸ seen)
      exact .more notHere head (ih notHere returned)

end Snappy.FrameCompress.X86_64
