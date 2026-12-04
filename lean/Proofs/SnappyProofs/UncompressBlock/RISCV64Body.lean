import SnappyProofs.UncompressBlock.RISCV64PublicSchedule

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)
open EthLib.Networking.Snappy

theorem replay_element {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (loop : LoopEntry call current consumed produced)
    (available : consumed < call.place.source.size) :
    ∃ next trace, trace.length ≤ perElementBound call ∧
      trace = headerSchedule call.place consumed produced.size
        (headerControl call.place.output.size produced.size
          (call.place.input[consumed]'(by rw [entry.inputSize]; exact available))
          (call.place.input.drop (consumed + 1))) ∧ ScopedPath call.place trace current.machine next.machine ∧
      ElementExit call next (consumed + 1) (relativeElement call.place.output.size
        (call.place.input[consumed]'(by rw [entry.inputSize]; exact available))
        (call.place.input.drop (consumed + 1)) produced) := by
  let tag := call.place.input[consumed]'(by rw [entry.inputSize]; exact available)
  obtain ⟨tagged, head, dispatch⟩ := replay_tag entry loop available
  have taggedPC : tagged.registers.pc = call.place.code + (if tag.toNat % 4 = 0 then 32#64 else 126#64) :=
    dispatch.pc
  by_cases literal : tag.toNat % 4 = 0
  · rw [ite_eq_left literal] at taggedPC
    obtain ⟨next, body, schedule, path, output, size⟩ :=
      replay_literal_element entry dispatch.position taggedPC tag dispatch.tagWord literal
    refine ⟨next, head ++ body, ?_, ?_, dispatch.replay.append path, output⟩
    · rw [List.length_append, dispatch.length, perElementBound]
      omega
    · rw [dispatch.schedule, schedule, header_literal_schedule entry available tag literal]
  · rw [ite_eq_right literal] at taggedPC
    obtain ⟨next, body, schedule, path, output, size⟩ :=
      replay_copy_element entry dispatch.position taggedPC tag dispatch.tagWord dispatch.kindWord literal
    refine ⟨next, head ++ body, ?_, ?_, dispatch.replay.append path, output⟩
    · rw [List.length_append, dispatch.length, perElementBound]
      omega
    · rw [dispatch.schedule, schedule, header_copy_schedule entry available tag literal]

def finishDecode (call : Invocation) (answer : Option ByteArray) : Option ByteArray :=
  answer.filter fun bytes => bytes.size = call.place.output.size

def suffixResult (call : Invocation) (consumed : Nat) (produced : ByteArray) (fuel : Nat) : Option ByteArray :=
  finishDecode call ((decompressElements call.place.output.size (call.place.input.drop consumed) produced fuel).toOption)

private theorem suffix_exhausted {call : Invocation} (entry : Entry call) {consumed : Nat}
    (exhausted : consumed = call.place.source.size) (produced : ByteArray) (fuel : Nat) :
    suffixResult call consumed produced fuel = finalAnswer call produced := by
  have empty : call.place.input.drop consumed = [] := List.drop_eq_nil_of_le (by rw [entry.inputSize, exhausted]; exact Nat.le_refl _)
  simp [suffixResult, empty, decompressElements, Except.toOption, finalAnswer, finishDecode, Option.filter_some]

def suffixTape (call : Invocation) (consumed produced fuel : Nat) : List ControlHeader :=
  controlTape call.place.output.size (call.place.input.drop consumed) produced fuel

private theorem tape_exhausted {call : Invocation} (entry : Entry call) {consumed : Nat}
    (exhausted : consumed = call.place.source.size) (produced fuel : Nat) :
    suffixTape call consumed produced fuel = [] := by
  have empty : call.place.input.drop consumed = [] := List.drop_eq_nil_of_le (by rw [entry.inputSize, exhausted]; exact Nat.le_refl _)
  cases fuel <;> simp [suffixTape, empty, controlTape]

theorem replay_suffix {call : Invocation} (entry : Entry call) (fuel : Nat)
    {current : View} {consumed : Nat} {produced : ByteArray}
    (loop : LoopEntry call current consumed produced) (enough : call.place.source.size - consumed ≤ fuel) :
    ∃ next trace, trace.length ≤ fuel * perElementBound call + 4 ∧
      trace = scheduleSteps call.place consumed produced.size (suffixTape call consumed produced.size fuel) ∧
      ScopedPath call.place trace current.machine next.machine ∧
      Done call next (suffixResult call consumed produced fuel) := by
  induction fuel generalizing current consumed produced with
  | zero =>
    have inputBound := loop.1.inputBound
    have exhausted : consumed = call.place.source.size := by omega
    obtain ⟨next, trace, size, schedule, path, result⟩ := replay_exhausted entry loop exhausted
    exact ⟨next, trace, by rw [size]; simp, by rw [tape_exhausted entry exhausted]; exact schedule, path, by rwa [suffix_exhausted entry exhausted]⟩
  | succ fuel ih =>
    have inputBound := loop.1.inputBound
    by_cases exhausted : consumed = call.place.source.size
    · obtain ⟨next, trace, size, schedule, path, result⟩ := replay_exhausted entry loop exhausted
      exact ⟨next, trace, by rw [size]; omega, by rw [tape_exhausted entry exhausted]; exact schedule, path, by rwa [suffix_exhausted entry exhausted]⟩
    · have available : consumed < call.place.source.size := by omega
      have valid : consumed < call.place.input.length := by rwa [entry.inputSize]
      let tag := call.place.input[consumed]'valid
      let rest := call.place.input.drop (consumed + 1)
      have cons : call.place.input.drop consumed = tag :: rest := by
        rw [← List.getElem_cons_drop valid]
      obtain ⟨selected, head, headSize, headSchedule, headPath, outcome⟩ := replay_element entry loop available
      unfold suffixResult
      rw [cons, decompressElements_first]
      have action : ElementExit call selected (consumed + 1) (relativeElement call.place.output.size tag rest produced) :=
        outcome
      have observed := observeHeader_matches call.place.output.size produced tag rest
      change _ = (headerControl call.place.output.size produced.size tag rest).next at observed
      cases result : relativeElement call.place.output.size tag rest produced with
      | none =>
        rw [result] at action
        obtain ⟨next, tail, tailSize, tailSchedule, done, refused⟩ := replay_refusal entry action
        refine ⟨next, head ++ tail, ?_, ?_, headPath.append done, refused⟩
        · rw [List.length_append, tailSize, Nat.succ_mul]
          omega
        · rw [suffixTape, cons, controlTape, scheduleSteps, ← observed]
          rw [headSchedule, tailSchedule, result]
          rfl
      | some accepted =>
        rw [result] at action
        have progressed : LoopEntry call selected (consumed + 1 + accepted.1) accepted.2 := action
        have enoughNext : call.place.source.size - (consumed + 1 + accepted.1) ≤ fuel := by omega
        obtain ⟨next, tail, tailSize, tailSchedule, done, output⟩ := ih progressed enoughNext
        refine ⟨next, head ++ tail, ?_, ?_, headPath.append done, ?_⟩
        · rw [List.length_append, Nat.succ_mul]
          omega
        · rw [suffixTape, cons, controlTape, scheduleSteps, ← observed, headSchedule, tailSchedule, result]
          simp only [Option.map_some, suffixTape, rest, List.drop_drop]
          rfl
        · simpa only [suffixResult, Option.bind_some, rest, List.drop_drop, Nat.add_comm accepted.1] using output

end Snappy.UncompressBlock.RISCV64
