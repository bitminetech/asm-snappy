import SnappyProofs.FrameCompress.X86_64CopyGrants

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.CompressBlock.X86_64 (ContainsByte Extent)
open EthLib.Networking.Encoding.Varint

set_option maxHeartbeats 3000000

private theorem grant_varint_check (s : Invocation) {known : Val → Prop} :
    Grants s known (varintCheck s.place.code) := by
  apply grants_fixed
  intro row occurs event member
  simp only [varintCheck, List.mem_cons, List.not_mem_nil, or_false] at occurs
  rcases occurs with rfl | rfl <;> simp only [List.mem_singleton] at member <;> subst event <;>
    apply fetch_wrapper <;> decide

private theorem grant_varint_last {s : Invocation} {known : Val → Prop} {dst : Val}
    (store : RowGrant s known ⟨.write, dst, 1⟩) :
    Grants s known (varintLast s.place.code dst) := by
  apply grants_fixed
  intro row occurs event member
  simp only [varintLast, List.mem_cons, List.not_mem_nil, or_false] at occurs
  rcases occurs with rfl | rfl
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    (first | subst event | (rcases member with h | h <;> subst event))
    all_goals first | exact store | (apply fetch_wrapper <;> decide)

private theorem grant_varint_more {s : Invocation} {known : Val → Prop} {dst : Val}
    (store : RowGrant s known ⟨.write, dst, 1⟩) :
    Grants s known (varintMore s.place.code dst) := by
  apply grants_fixed
  intro row occurs event member
  simp only [varintMore, List.mem_cons, List.not_mem_nil, or_false] at occurs
  rcases occurs with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    (first | subst event | (rcases member with h | h <;> subst event))
    all_goals first | exact store | (apply fetch_wrapper <;> decide)

theorem grant_varint {s : Invocation} {known : Val → Prop} {dst : Val} {n : Nat}
    (fuel : Nat) (output : ∀ a, ContainsByte dst fuel a → writes s a) :
    Grants s known (varintTrace s.place.code dst n fuel) := by
  induction fuel generalizing dst n with
  | zero => exact Grants.nil s known
  | succ fuel ih =>
    rw [varintTrace]
    apply Grants.append (grant_varint_check s)
    split
    · exact grant_varint_last (write_span_grant (by omega) output)
    · apply Grants.append (grant_varint_more (write_span_grant (by omega) output))
      have recursive := ih (dst := dst + 1#64) (n := n / 128) (fun a ⟨i, hi, eq⟩ =>
        output a ⟨1 + i, by omega, by
          simpa only [BitVec.ofNat_add, BitVec.add_assoc] using eq⟩)
      exact recursive.mono (fun _ hit => .inl (.inl hit))

private theorem head_written {rows : List (List Access)} {dst a : Val}
    (observed : ∃ row ∈ rows, (⟨.write, dst, 1⟩ : Access) ∈ row)
    (hit : ContainsByte dst 1 a) : WrittenRows rows a := by
  obtain ⟨row, inTrace, inRow⟩ := observed
  exact ⟨row, inTrace, _, inRow, rfl, hit⟩

theorem varint_written {base dst : Val} {n : Nat} (fuel : Nat) {a : Val}
    (hit : ContainsByte dst (encodeAux n fuel).length a) :
    WrittenRows (varintTrace base dst n fuel) a := by
  induction fuel generalizing dst n with
  | zero =>
    obtain ⟨i, hi, _⟩ := hit
    change i < 0 at hi
    omega
  | succ fuel ih =>
    rw [varintTrace, WrittenRows.append]
    apply Or.inr
    by_cases short : n < 128
    · rw [ite_eq_left short]
      exact head_written (by
        unfold varintLast
        exact ⟨_, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩)
        (by simpa [encodeAux, groupSize, payloadBits, short] using hit)
    · rw [ite_eq_right short, WrittenRows.append]
      obtain ⟨i, hi, eq⟩ := hit
      have bound : i < 1 + (encodeAux (n / 128) fuel).length := by
        simpa [encodeAux, groupSize, payloadBits, short, Nat.add_comm 1] using hi
      by_cases first : i = 0
      · subst i
        exact .inl (head_written (by
          unfold varintMore
          exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            List.mem_cons_of_mem _ List.mem_cons_self⟩) ⟨0, by decide, eq⟩)
      · apply Or.inr
        exact ih ⟨i - 1, by omega, by
          have add := congrArg (BitVec.ofNat 64) (show 1 + (i - 1) = i by omega)
          rw [← BitVec.ofNat_add_ofNat] at add
          rw [eq, BitVec.add_assoc, add]⟩

end Snappy.FrameCompress.X86_64
