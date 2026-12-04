import SnappyProofs.FrameCompress.ARM64Prefix
import SnappyProofs.FrameCompress.ARM64Return

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64
  (prelude stackBase epilogue epilogue_stack epilogue_link epilogue_registers stackRegisters StackReadable)

structure Refusal (initial : Invocation) (finish : State) : Prop where
  returnAddress : finish.pc = initial.cpu.readReg64 .lr
  status : finish.readReg64 .x0 = 1
  sp : finish.sp = initial.cpu.sp
  preserved : ∀ i : Fin stackRegisters.length, finish.readReg64 stackRegisters[i] = initial.cpu.readReg64 stackRegisters[i]
  mem : finish.mem = (prelude initial.cpu).mem
  live : finish.status = .Running

theorem Entry.frame_aligned {s : Invocation} (entry : Entry s) :
    (stackFloor s.cpu).toNat % 16 = 0 := by
  rw [stackFloor, BitVec.toNat_sub_of_le entry.frameAboveZero]
  have align := entry.stackAligned
  have room := entry.frameAboveZero
  change 128 ≤ s.cpu.sp.toNat at room
  change (s.cpu.sp.toNat - 128) % 16 = 0
  omega

theorem Entry.frame_sp_aligned {s : Invocation} (entry : Entry s) {cpu : State}
    (frame : cpu.sp = stackFloor s.cpu) : cpu.spAligned = true := by
  have zero : (stackFloor s.cpu &&& 15#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (stackFloor s.cpu).toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact entry.frame_aligned
  simp [State.spAligned, frame, zero]

theorem replay_refusal_observed {s : Invocation} (entry : Entry s) (small : rejected s.place) :
    ∃ finish count, LocalPath s.place.code count (Schedule.prefix s ++
      [Schedule.fetch s.place.code 448] ++ Schedule.epilogue s.place.code (stackFloor s.cpu)) s.cpu finish ∧
      count ≤ 35 ∧ Refusal s finish := by
  obtain ⟨body, _, path, bound, initialReplay⟩ := replay_prefix_observed entry
  have atFailure : body.pc = smallBufferLabel s.place.code := by simpa only [small, ite_true] using initialReplay.pc
  have readable : StackReadable body.mem body.sp := by
    intro i room
    rw [initialReplay.memory, initialReplay.sp]
    exact prelude_read (entry.stackRead i room)
  obtain ⟨exit, status, memory⟩ := reject_small_buffer_observed initialReplay.image initialReplay.live atFailure
    (entry.frame_sp_aligned initialReplay.sp) readable
  let failed := assign body .x0 1
  have stack : failed.sp = stackBase s.cpu := initialReplay.sp
  have saved : Snappy.GetUncompressedLength.ARM64.StackSaved s.cpu failed.mem := initialReplay.saved
  have traced := path.append exit
  rw [initialReplay.sp, ← List.append_assoc] at traced
  exact ⟨epilogue failed, _, traced, by omega, ⟨epilogue_link stack saved, status,
    epilogue_stack stack, epilogue_registers stack saved, memory.trans initialReplay.memory, initialReplay.live⟩⟩

theorem replay_refusal {s : Invocation} (entry : Entry s) (small : rejected s.place) :
    ∃ finish count trace, LocalPath s.place.code count trace s.cpu finish ∧ count ≤ 35 ∧ Refusal s finish := by
  obtain ⟨finish, count, path, limit, fields⟩ := replay_refusal_observed entry small
  exact ⟨finish, count, _, path, limit, fields⟩

end Snappy.FrameCompress.ARM64
