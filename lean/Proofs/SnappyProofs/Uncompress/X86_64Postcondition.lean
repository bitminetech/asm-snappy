import SnappyProofs.Uncompress.X86_64CalleeOwnership

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

private theorem static_front {s : Invocation} {r : Snappy.ReadLength.X86_64.CallState}
    {readCount : Nat} {cpu : Cpu} {initial guarded}
    (entry : Entry s) (read : ReadTransition s r readCount initial)
    (guard : GuardRun s r cpu guarded) :
    StaticTrace s (frontTrace s ++ initial ++ guarded) := by
  have check : StaticTrace s guarded := (guard_trace_shape entry read guard).symm ▸ guard_owned entry
  exact ((front_owned entry).append (reader_owned entry read)).append check

theorem authorized_execution {s : Invocation} {trace : List (List Access)} (entry : Entry s)
    (shape : TraceLayout s trace) :
    Authorized s [] trace := by
  cases shape with
  | malformed read guard _ =>
    exact static_authorized ((static_front entry read guard).append (refusal_owned entry .corrupt)) []
  | inadequate read guard _ _ =>
    exact static_authorized ((static_front entry read guard).append (refusal_owned entry .bufferTooSmall)) []
  | @decoded r cpu count n used rawCount initial guarded d raw tail read guard parsed ready layout call shape =>
    let first := frontTrace s ++ initial ++ guarded ++ preparationTrace cpu
    have prepared : StaticTrace s (preparationTrace cpu) :=
      (prepare_trace_shape entry ready read.reference).symm ▸ preparation_owned entry
    have head : Authorized s [] first := static_authorized ((static_front entry read guard).append prepared) []
    have block : Authorized s first (decoderEvents raw) := by
      simpa using (decoder_owned entry ready layout parsed call).prepend first
    have suffix : StaticTrace s tail := by
      rw [shape]
      have pc : d.cpu.rip = s.place.code + 106#64 := call.abi.2.1.trans layout.link
      have check : StaticTrace s (decoderCheckTrace d.cpu) := by
        rw [decoder_check_shape pc call.abi.2.2.1]
        exact own_pure_rows entry (by decide +kernel)
      apply StaticTrace.append _ (restore_owned entry)
      apply StaticTrace.append check
      split
      · exact publication_owned entry (by have enough := ready.capacity; omega)
      · simp [StaticTrace]
    have firstAndBlock := head.append (by simpa using block)
    exact firstAndBlock.append (static_authorized suffix _)

theorem termination (verified : CalleeProofs) (s : Invocation) (entry : Entry s) :
    ∃ finish n trace, Runs s finish n trace := by
  obtain ⟨finish, trace, done⟩ := complete verified entry
  exact ⟨{s with cpu := finish}, trace.length, trace, as_runs done⟩

theorem complete_trace (verified : CalleeProofs) {s final : Invocation} {n : Nat} {trace : List (List Access)}
    (entry : Entry s) (run : Runs s final n trace) : TraceLayout s trace := by
  obtain ⟨finish, events, done⟩ := complete verified entry
  have ⟨_, _, shape⟩ := complete_unique entry (as_runs done) run
  exact shape ▸ done.shape

theorem completed_correct (verified : CalleeProofs) {s final : Invocation} {n : Nat} {trace : List (List Access)}
    (entry : Entry s) (run : Runs s final n trace) :
    n ≤ expected.bound s ∧ ReferenceAt s final.cpu ∧ Footprint s final trace ∧ ABI s final ∧ Effects s final := by
  obtain ⟨cpu, observed, done⟩ := complete verified entry
  obtain ⟨same, steps, events⟩ := complete_unique entry (as_runs done) run
  have execution := authorized_execution entry done.shape
  subst observed
  have chosen : {s with cpu := cpu} = final := by
    obtain ⟨place, grants, _, _, _, _⟩ := run
    cases final
    cases place
    cases grants
    cases same
    rfl
  refine ⟨steps ▸ done.bounded, same ▸ done.reference, ⟨?_, same ▸ done.protectedMemory⟩,
    chosen ▸ done.abi, chosen ▸ done.effects⟩
  intro previous group rest separated access present
  have owned := execution.at separated access present
  exact ⟨owned, owned_foreign owned⟩

end Snappy.Uncompress.X86_64
