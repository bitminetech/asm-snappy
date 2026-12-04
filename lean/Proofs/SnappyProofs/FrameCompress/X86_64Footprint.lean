import SnappyProofs.FrameCompress.X86_64RoundGrants

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

theorem LoopSchedule.grants {s : Invocation} {position cursor : Nat} {body : List UInt8}
    {rows : List (List Access)} (entry : Entry s) (schedule : LoopSchedule s position cursor body rows)
    (known : Val → Prop) : Grants s known rows := by
  induction schedule generalizing known with
  | done _ _ _ => exact grant_chunk_check s
  | more _ round observed _ ih =>
    rw [observed]
    exact (round.grants entry).append (ih _)

private theorem prefix_grants_bank (s : Invocation) {address : Val}
    (hit : (savedBank s).contains address) : WrittenRows (prefixTrace s) address := by
  unfold prefixTrace
  simp only [List.append_assoc]
  exact WrittenRows.append.mpr (.inl (the_bank_written s hit))

theorem FunctionalCall.full_footprint {s t : Invocation} {trace : List Observation}
    (entry : Entry s) (call : FunctionalCall s t trace) : footprint s t trace := by
  apply grants_footprint call
  rcases call.schedule with ⟨_, seen⟩ | ⟨success, _, middle, schedule, _, _, seen⟩
  · rw [seen]
    exact (grant_prefix s).append (grant_refusal s (fun _ hit => .inr (prefix_grants_bank s hit)))
  · rw [seen]
    simp only [List.append_assoc]
    have built : 10 ≤ SnappyReference.frameBound s.place.input.size := by
      unfold SnappyReference.frameBound
      have identifier : EthLib.Networking.Snappy.streamIdentifier.length = 10 := rfl
      omega
    have enough : 34 ≤ s.place.outputCapacity := by
      unfold capacityRefused at success
      have cap : 24 + SnappyReference.frameBound s.place.input.size ≤ s.place.outputCapacity := by omega
      omega
    apply Grants.append (grant_prefix s)
    apply Grants.append (grant_stream s enough)
    apply Grants.append (schedule.grants entry _)
    apply Grants.append (grant_publish s (by omega))
    exact grant_restore s (fun _ hit => .inl (.inl (.inl (.inr (prefix_grants_bank s hit)))))

end Snappy.FrameCompress.X86_64
