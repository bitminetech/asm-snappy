import SnappyProofs.FrameCompress.ARM64Loop
import SnappyProofs.FrameCompress.ARM64LoopStart

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64
  (StackReadable StackSaved epilogue epilogue_registers epilogue_stack epilogue_link stackRegisters)

private theorem inWordDisjoint {s : Invocation} (entry : Entry s) {i j : Nat}
    (left : i < s.place.target.size) (right : j < s.place.target.size) (neq : i ≠ j) :
    targetOffset s.place i ≠ targetOffset s.place j := by
  intro same
  have mapped := entry.mapped s.place.target (by simp)
  unfold SupportedExtent at mapped
  have equal : BitVec.ofNat 64 i = BitVec.ofNat 64 j := (BitVec.add_right_inj s.place.target.base).mp same
  have w := congrArg BitVec.toNat equal
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at w
  exact neq w

structure FinishedBody (s : Invocation) (body finish : State) (framed : List UInt8) : Prop where
  pc : finish.pc = s.cpu.readReg64 .lr
  sp : finish.sp = s.cpu.sp
  live : finish.status = .Running
  returnCode : finish.readReg64 .x0 = 0
  preserved : ∀ i : Fin stackRegisters.length, finish.readReg64 stackRegisters[i] = s.cpu.readReg64 stackRegisters[i]
  memory : finish.mem = (body.mem.write64 (targetOffset s.place 8) 24#64).write64
    (targetOffset s.place 16) (BitVec.ofNat 64 (10 + framed.length))
  protectedMemory : Protected s finish.mem
  stream : ∀ i, (within : i < framed.length) →
    finish.mem.read8 (targetOffset s.place (34 + i)) = (framed[i]'within).toBitVec
  targetOutside : ∀ i < s.place.target.size, (i < 8 ∨ 24 ≤ i) →
    finish.mem.cells (targetOffset s.place i) = body.mem.cells (targetOffset s.place i)

set_option maxHeartbeats 12000000 in
theorem finish_body_observed {s : Invocation} {initial body : State} {framed : List UInt8} {chunks : Nat}
    (entry : Entry s) (done : LoopResult s initial body 0 34 framed chunks) :
    ∃ finish, LocalPath s.place.code 13 (Schedule.publish s.place.code s.place.target.base ++
      Schedule.epilogue s.place.code (stackFloor s.cpu)) body finish ∧ FinishedBody s body finish framed := by
  have enough := done.capacity
  have extent := entry.capacityFits
  have writable : body.mem.canWrite s.place.target.base s.place.outputCapacity = true := by
    unfold Memory.canWrite
    rw [allPerm_eq done.immutable.permissions]
    exact entry.outputWrite
  have first : body.mem.canWrite (body.readReg64 .x22 + 8#64) 8 = true := by
    rw [done.target]
    exact canWrite_slice writable 8 8 (by omega)
  have second : body.mem.canWrite (body.readReg64 .x22 + 16#64) 8 = true := by
    rw [done.target]
    exact canWrite_slice writable 16 8 (by omega)
  have length : framedLengthWord body = BitVec.ofNat 64 (10 + framed.length) := by
    rw [framedLengthWord, done.target, done.output, targetOffset, BitVec.ofNat_add, BitVec.ofNat_add]
    bv_omega
  have published : publishedMemory body = (body.mem.write64 (targetOffset s.place 8) 24#64).write64
      (targetOffset s.place 16) (BitVec.ofNat 64 (10 + framed.length)) := by
    rw [publishedMemory, done.target, length]
    rfl
  have keep : Protected s (publishedMemory body) := by
    rw [published]
    have valid := entry.region_valid s.place.target (by simp)
    have first := done.immutable.store entry s.place.target valid entry.targetSeparate 8 .X64
      (by change 16 ≤ s.place.target.size; omega) 24#64
    exact first.store entry s.place.target valid entry.targetSeparate 16 .X64
      (by change 24 ≤ s.place.target.size; omega) _
  have code : Loaded s.place.code (publishedMemory body) := keep.wrapper_image entry
  obtain ⟨bodyExit, written, atExit, bodyMem, ok, statusSp, live⟩ :=
    replay_publish_observed (done.immutable.wrapper_image entry) done.running done.pc first second code
  have frame : bodyExit.sp = stackFloor s.cpu := statusSp.trans done.stack
  have lowStack (i : Nat) (inside : i < 128) :
      bodyExit.mem.cells (stackFloor s.cpu + BitVec.ofNat 64 i) =
        body.mem.cells (stackFloor s.cpu + BitVec.ofNat 64 i) := by
    have first (offset : Nat) (bound : offset + 8 ≤ 24) :
        ∀ j < 8, stackFloor s.cpu + BitVec.ofNat 64 i ≠ targetOffset s.place offset + BitVec.ofNat 64 j := by
      intro j within
      rw [targetOffset_add]
      exact entry.frame_output (offset := offset + j) inside (by omega)
    rw [bodyMem, published, write64_cells_outside _ _ _ _ (first 16 (by decide)),
      write64_cells_outside _ _ _ _ (first 8 (by decide))]
  have bodyPerm : ∀ a, bodyExit.mem.perm a = body.mem.perm a := by
    intro a
    rw [bodyMem, published, write64_perm, write64_perm]
  have saved : StackSaved s.cpu bodyExit.mem := by
    intro i
    have a : i.val < 12 := i.isLt
    refine (read64_eq_of_cells _ _ _ ?_).trans (done.saved i)
    intro j within
    change bodyExit.mem.cells (stackFloor s.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j) =
      body.mem.cells (stackFloor s.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact lowStack _ (by omega)
  have readable : StackReadable bodyExit.mem bodyExit.sp := by
    intro i within
    rw [frame]
    apply readable_of_window bodyPerm
    · intro j lane
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact lowStack (i + j) (by omega)
    · rw [← done.stack]
      exact done.readable i within
  have returned := returnFromFrame_observed (bodyMem ▸ code) (live.trans done.running) atExit
    (entry.frame_sp_aligned frame) readable
  have unchanged := Snappy.GetUncompressedLength.ARM64.epilogue_unchanged_fields bodyExit
  have memory := unchanged.1.trans (bodyMem.trans published)
  have outside : ∀ i < s.place.target.size, (i < 8 ∨ 24 ≤ i) →
      (epilogue bodyExit).mem.cells (targetOffset s.place i) = body.mem.cells (targetOffset s.place i) := by
    intro i within off
    rw [memory]
    have apart (start : Nat) (inRange : 8 ≤ start ∧ start + 8 ≤ 24) :
        ∀ j < 8, targetOffset s.place i ≠ targetOffset s.place start + BitVec.ofNat 64 j := by
      intro j lane
      rw [targetOffset_add]
      exact inWordDisjoint entry within (by omega) (by omega)
    rw [write64_cells_outside _ _ _ _ (apart 16 (by decide)), write64_cells_outside _ _ _ _ (apart 8 (by decide))]
  rw [done.target] at written
  rw [frame] at returned
  refine ⟨epilogue bodyExit, written.append returned, ⟨epilogue_link frame saved, epilogue_stack frame,
    unchanged.2.1.trans (live.trans done.running), unchanged.2.2.1.trans ok, epilogue_registers frame saved,
    memory, (unchanged.1.trans bodyMem) ▸ keep, ?_, outside⟩⟩
  intro i fits
  have same := outside (34 + i) (by omega) (.inr (by omega))
  simpa only [Memory.read8, same] using done.bytes i fits

theorem finish_body {s : Invocation} {initial body : State} {framed : List UInt8} {chunks : Nat}
    (entry : Entry s) (done : LoopResult s initial body 0 34 framed chunks) :
    ∃ finish trace, LocalPath s.place.code 13 trace body finish ∧ FinishedBody s body finish framed := by
  obtain ⟨finish, path, facts⟩ := finish_body_observed entry done
  exact ⟨finish, _, path, facts⟩

end Snappy.FrameCompress.ARM64
