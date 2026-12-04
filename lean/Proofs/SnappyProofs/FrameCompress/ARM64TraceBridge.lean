import SnappyProofs.FrameCompress.ARM64BlockCounted
import SnappyProofs.FrameCompress.ARM64CrcCounted
import SnappyProofs.FrameCompress.ARM64Postconditions

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)
open Snappy.ReadLength.ARM64 (Region)

def eligible (s : Invocation) (pc : Addr) : Prop :=
  ∀ lane < 4, fetches s (pc + BitVec.ofNat 64 lane)

private theorem eligible_at {s : Invocation} {r : Region} (member : r ∈ executable s.place)
    (offset : Nat) (fits : offset + 4 ≤ r.size) : eligible s (r.base + BitVec.ofNat 64 offset) := by
  intro lane inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨r, member, offset + lane, by omega, rfl⟩

theorem MachinePath.counted {s : Invocation} {before after : State} {count : Nat} {trace : List Access}
    (run : MachinePath s.place.code count trace before after) :
    Counted s.place.code (eligible s) before after count trace := by
  induction run with
  | wrapper path =>
    apply path.counted
    intro i
    have fits : i.val < 120 := i.isLt
    exact eligible_at (r := wrapperRegion s.place) (by simp [executable]) (4 * i.val)
      (by change 4 * i.val + 4 ≤ 480; omega)
  | checksum atCRC entry checked =>
    apply crc_counted _ entry checked
    intro i
    have fits : i.val < 20 := i.isLt
    rw [crcAddress, atCRC]
    exact eligible_at (r := crcRegion s.place) (by simp [executable]) (4 * i.val)
      (by change 4 * i.val + 4 ≤ 80; omega)
  | block result =>
    apply encoder_counted _ result.runs
    intro i
    have fits : i.val < 206 := i.isLt
    exact eligible_at (r := blockRegion s.place) (by simp [executable]) (4 * i.val)
      (by change 4 * i.val + 4 ≤ 824; omega)
  | append _ _ first second => exact first.append second

theorem Entry.link_not_eligible {s : Invocation} (entry : Entry s) :
    ¬eligible s (s.cpu.readReg64 .lr) := by
  intro observed
  have first := observed 0 (by decide)
  have address : fetches s (s.cpu.readReg64 .lr) := by simpa using first
  obtain ⟨region, member, index, fits, pc⟩ := address
  have range := entry.region_valid region (List.mem_append_left _ (List.mem_append_left _ member))
  unfold Region.valid at range
  have number := congrArg BitVec.toNat pc
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : index < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : region.base.toNat + index < 2 ^ 64)] at number
  apply entry.linkOutside region member
  unfold Region.contains
  change region.base.toNat ≤ (s.cpu.readReg64 .lr).toNat ∧
    (s.cpu.readReg64 .lr).toNat + 1 ≤ region.base.toNat + region.size
  omega

theorem Counted.nonzero_at_continuation {s : Invocation} {finish : State} {steps : Nat} {trace : List Access}
    (entry : Entry s) (run : Counted s.place.code (eligible s) s.cpu finish steps trace)
    (ret : finish.pc = s.cpu.readReg64 .lr) : 0 < steps := by
  cases run with
  | done =>
    have starts : eligible s s.cpu.pc := by
      rw [entry.pc]
      simpa [wrapperRegion] using (eligible_at (s := s) (r := wrapperRegion s.place) (by simp [executable]) 0 (by change 0 + 4 ≤ 480; decide))
    exact (entry.link_not_eligible (ret ▸ starts)).elim
  | more => omega

theorem replay_completed (s : Invocation) (admitted : CallEntry s) :
    ∃ finish steps trace, completed s (withCpu s finish) steps trace ∧
      MachinePath s.place.code steps trace s.cpu finish ∧ steps ≤ bound s ∧
      InvocationResult s finish := by
  obtain ⟨finish, n, trace, path, limit, result⟩ := replay_frame_compress s admitted.1 admitted.2
  have counted : Counted s.place.code (eligible s) s.cpu finish n trace := path.counted
  have run := counted.complete result.ret admitted.1.link_not_eligible
    (counted.nonzero_at_continuation admitted.1 result.ret)
  exact ⟨finish, n, trace, ⟨rfl, run⟩, path, limit, result⟩

theorem completed_functional {s t : Invocation} {n : Nat} {events : List Access}
    (entry : CallEntry s) (run : completed s t n events) :
    n ≤ bound s ∧ reference s t ∧ abi s t ∧ (expected.effects s t) := by
  obtain ⟨finish, _, _, unique, path, limit, outcome⟩ := replay_completed s entry
  obtain ⟨same, measure, _⟩ := run.2.deterministic unique.2
  have final : t = withCpu s finish := by
    cases t
    cases run.1
    cases same
    rfl
  rw [final, measure]
  exact ⟨limit, outcome.reference entry.1, outcome.abi path, path.runtime⟩

end Snappy.FrameCompress.ARM64
