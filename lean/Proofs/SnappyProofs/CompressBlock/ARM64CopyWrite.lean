import SnappyProofs.CompressBlock.ARM64CopyPath
import SnappyProofs.CompressBlock.ARM64ResumeProbe

namespace Snappy.CompressBlock.ARM64

open Arm64

theorem fixed_copy_image {base dst offset : Addr} {m : Memory} {tag : BitVec 8}
    (loaded : HasImage base m) (access : FragmentGrant base m dst) :
    HasImage base (fixedCopyMemory m dst offset tag) := by
  unfold fixedCopyMemory
  apply half_image (write_byte_preserves_image loaded access.tagOutside) access.lowOutside
  have next : dst + 1#64 + 1#64 = dst + 2#64 := by rw [BitVec.add_assoc]; rfl
  rw [next]
  exact access.highOutside

theorem FragmentAccess.finalImage {base dst offset : Addr} {m : Memory} {length : Nat}
    (access : FragmentAccess base m dst offset length) :
    HasImage base (fragmentSchedule m dst offset length).memory := by
  induction length using Nat.strongRecOn generalizing m dst with
  | _ n ih =>
    rw [FragmentAccess] at access
    obtain ⟨image, grant⟩ := access
    by_cases full : 68 ≤ n
    · rw [dite_eq_left full] at grant
      rw [fragmentSchedule, dite_eq_left full]
      exact ih _ (by omega) grant.2
    · rw [dite_eq_right full] at grant
      by_cases more : 64 < n
      · rw [ite_eq_left more] at grant
        rw [fragmentSchedule, dite_eq_right full, ite_eq_left more]
        exact fixed_copy_image image grant
      · rw [fragmentSchedule, dite_eq_right full, ite_eq_right more]
        exact image

structure FinalCopyAccess (base : Addr) (m : Memory) (cursor offset length : Addr) : Prop where
  tagWrite : m.canWrite cursor 1 = true
  offsetWrite : m.canWrite (cursor + 1) (if shortCopy offset length then 1 else 2) = true
  tagOutside : OutsideCode base cursor
  offsetOutside : OutsideCode base (cursor + 1)

/-- Every linked copy instruction emits the exact EthLib sequence
and leaves the next output cursor on its first unwritten byte. -/
theorem copy_write {base : Addr} {s : State} {length : Nat}
    (running : s.status = .Running) (pc : s.pc = base + 344#64)
    (value : (s.readReg64 .x17).toNat = length) (minimum : 4 ≤ length) (fit : length ≤ 65536)
    (access : FragmentAccess base s.mem (s.readReg64 .x5) (s.readReg64 .x16) length)
    (lastAccess : let fragments := fragmentSchedule s.mem (s.readReg64 .x5) (s.readReg64 .x16) length
      FinalCopyAccess base fragments.memory fragments.cursor (s.readReg64 .x16) (BitVec.ofNat 64 fragments.remaining)) :
    ∃ st, EmitWithin base s st (length + 20) ∧ st.pc = base + 464#64 ∧ st.status = .Running ∧
      WriteSpan s.mem st.mem (s.readReg64 .x5) (referenceCopies (s.readReg64 .x16).toNat length) ∧
      st.readReg64 .x5 = s.readReg64 .x5 +
        BitVec.ofNat 64 (referenceCopies (s.readReg64 .x16).toNat length).length := by
  obtain ⟨prepared, fragmentSteps, ready, live, memory, cursor, remaining, offset, _, _⟩ :=
    copy_fragment_loop running pc value minimum access
  have loaded := access.finalImage
  have fragmentImage : HasImage base prepared.mem := by rw [memory]; exact loaded
  have lengthReg : prepared.readReg64 .x17 = BitVec.ofNat 64
      (fragmentSchedule s.mem (s.readReg64 .x5) (s.readReg64 .x16) length).remaining := by
    rw [← remaining, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have actualAccess : FinalCopyAccess base prepared.mem (prepared.readReg64 .x5)
      (prepared.readReg64 .x16) (prepared.readReg64 .x17) := by
    rw [memory, cursor, offset, lengthReg]
    exact lastAccess
  obtain ⟨st, finalSteps, pcEnd, liveEnd, memEnd, cursorEnd⟩ := final_copy_steps fragmentImage live ready
    actualAccess.tagWrite actualAccess.offsetWrite actualAccess.tagOutside actualAccess.offsetOutside
  have ⟨physical, next⟩ := scheduled_copy_encoding s.mem (s.readReg64 .x5) (s.readReg64 .x16) length minimum fit
  refine ⟨st, (fragmentSteps.append finalSteps).weaken (by omega), pcEnd, liveEnd, ?_, ?_⟩
  · rw [memEnd, memory, cursor, offset, lengthReg]
    exact physical
  · rw [cursorEnd, cursor, offset, lengthReg]
    exact next

end Snappy.CompressBlock.ARM64
