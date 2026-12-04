import SnappyProofs.UncompressBlock.X86_64Tag

namespace Snappy.UncompressBlock.X86_64

open X86

/-- Each transition specifies the real instruction and its byte offset. -/
def replaySegment (program : List (Nat × Instr)) (start : Cpu) : Cpu :=
  program.foldl (fun current instruction => step instruction.2 current) start

/-- The hypotheses about intermediate RIP, image and machine status are
discharged against the pinned semantics for each concrete segment. -/
inductive FetchedSegment (base : Val) : List (Nat × Instr) → Cpu → Prop where
  | done (start : Cpu) : FetchedSegment base [] start
  | next {start : Cpu} {offset : Nat} {instruction : Instr} {rest : List (Nat × Instr)} :
      AtEncoding offset instruction →
      start.rip = base + BitVec.ofNat 64 offset →
      ImageLoaded base start.mem →
      start.ms = none →
      (step instruction start).ms = none →
      FetchedSegment base rest (step instruction start) →
      FetchedSegment base ((offset, instruction) :: rest) start

theorem FetchedSegment.retires {base : Val} {program : List (Nat × Instr)} {start : Cpu}
    (valid : FetchedSegment base program start) :
    ∃ events, events.length = program.length ∧ Traced base events start (replaySegment program start) := by
  induction valid with
  | done state => exact ⟨[], rfl, .done state⟩
  | next encoding pc image running live _ ih =>
    obtain ⟨event, one, first⟩ := replay_encoding encoding image pc running live
    obtain ⟨events, count, tail⟩ := ih
    exact ⟨event ++ events, by simp [one, count, Nat.add_comm], first.append tail⟩

end Snappy.UncompressBlock.X86_64
