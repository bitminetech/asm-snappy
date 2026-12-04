import SnappyProofs.FrameCompress.X86_64FixedGrants

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.CompressBlock.X86_64 (ContainsByte Extent)

set_option maxHeartbeats 3500000

theorem read_span_grant {s : Invocation} {known : Val → Prop} {src : Val} {width n : Nat}
    (fit : width ≤ n)
    (input : ∀ a, ContainsByte src n a → borrowedReads s a ∨ writes s a ∧ known a) :
    RowGrant s known ⟨.read, src, width⟩ :=
  fun a lane => input a (Snappy.CompressBlock.X86_64.ContainsByte.widen lane fit)

theorem write_span_grant {s : Invocation} {known : Val → Prop} {dst : Val} {width n : Nat}
    (fit : width ≤ n) (output : ∀ a, ContainsByte dst n a → writes s a) :
    RowGrant s known ⟨.write, dst, width⟩ :=
  fun a lane => output a (Snappy.CompressBlock.X86_64.ContainsByte.widen lane fit)

private theorem grant_copy_gate {s : Invocation} {known : Val → Prop} {top width : Nat}
    (fit : top + width + 2 ≤ 478) :
    Grants s known (gateAccess s.place.code top width) := by
  apply grants_fixed
  intro row rows event occurs
  simp only [gateAccess, List.mem_cons, List.not_mem_nil, or_false] at rows
  rcases rows with rfl | rfl
  all_goals
    simp only [List.mem_singleton] at occurs
    subst event
    apply fetch_wrapper
    omega

private theorem grant_word_access {s : Invocation} {known : Val → Prop} {src dst : Val}
    (kind : CopyKind) (input : RowGrant s known ⟨.read, src, 8⟩)
    (output : RowGrant s known ⟨.write, dst, 8⟩) :
    Grants s known (copy_word_trace s.place.code src dst kind) := by
  apply grants_fixed
  intro row rows event occurs
  simp only [copy_word_trace, List.mem_cons, List.not_mem_nil, or_false] at rows
  rcases rows with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at occurs
    (first | subst event | (rcases occurs with h | h <;> subst event))
    all_goals
      first
      | exact input
      | exact output
      | apply fetch_wrapper <;> cases kind <;> decide

private theorem grant_byte_access {s : Invocation} {known : Val → Prop} {src dst : Val}
    (kind : CopyKind) (input : RowGrant s known ⟨.read, src, 1⟩)
    (output : RowGrant s known ⟨.write, dst, 1⟩) :
    Grants s known (copy_byte_trace s.place.code src dst kind) := by
  apply grants_fixed
  intro row rows event occurs
  simp only [copy_byte_trace, List.mem_cons, List.not_mem_nil, or_false] at rows
  rcases rows with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at occurs
    (first | subst event | (rcases occurs with h | h <;> subst event))
    all_goals
      first
      | exact input
      | exact output
      | apply fetch_wrapper <;> cases kind <;> decide

private theorem move_inside {ptr : Val} {delta count : Nat} {a : Val}
    (hit : ContainsByte (ptr + BitVec.ofNat 64 delta) count a) :
    ContainsByte ptr (delta + count) a := by
  obtain ⟨i, member, eq⟩ := hit
  exact ⟨delta + i, by omega, by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using eq⟩

private theorem grant_copy_tail {s : Invocation} {known : Val → Prop} {src dst : Val}
    (kind : CopyKind) (n : Nat)
    (input : ∀ a, ContainsByte src n a → borrowedReads s a ∨ writes s a ∧ known a)
    (output : ∀ a, ContainsByte dst n a → writes s a) :
    Grants s known (copyTailTrace s.place.code src dst kind n) := by
  induction n generalizing src dst with
  | zero =>
    unfold copyTailTrace
    apply Grants.append (grant_copy_gate (by cases kind <;> decide))
    exact Grants.nil s _
  | succ n ih =>
    unfold copyTailTrace
    apply Grants.append (grant_copy_gate (by cases kind <;> decide))
    apply Grants.append
    · exact grant_byte_access kind
        ((read_span_grant (by omega) input).mono (fun _ h => .inl h))
        (write_span_grant (by omega) output)
    · have bumped := ih (src := src + 1#64) (dst := dst + 1#64)
        (fun a hit => input a (by simpa only [Nat.add_comm 1 n] using move_inside (delta := 1) hit))
        (fun a hit => output a (by simpa only [Nat.add_comm 1 n] using move_inside (delta := 1) hit))
      exact bumped.mono (fun _ h => .inl (.inl h))

theorem grant_copy {s : Invocation} {known : Val → Prop} {src dst : Val}
    (kind : CopyKind) (count : Nat)
    (input : ∀ a, ContainsByte src count a → borrowedReads s a ∨ writes s a ∧ known a)
    (output : ∀ a, ContainsByte dst count a → writes s a) :
    Grants s known (copyTrace s.place.code src dst kind count) := by
  induction count using Nat.strongRecOn generalizing src dst with
  | ind n ih =>
    rw [copyTrace]
    apply Grants.append (grant_copy_gate (by cases kind <;> decide))
    split
    · exact (grant_copy_tail kind n input output).mono (fun _ h => .inl h)
    · rename_i long
      apply Grants.append
      · exact grant_word_access kind
          ((read_span_grant (by omega) input).mono (fun _ h => .inl h))
          (write_span_grant (by omega) output)
      · have countEq : 8 + (n - 8) = n := by omega
        have bumped := ih (n - 8) (by omega) (src := src + 8#64) (dst := dst + 8#64)
          (fun a hit => input a (countEq ▸ move_inside (delta := 8) hit))
          (fun a hit => output a (countEq ▸ move_inside (delta := 8) hit))
        exact bumped.mono (fun _ h => .inl (.inl h))

end Snappy.FrameCompress.X86_64
