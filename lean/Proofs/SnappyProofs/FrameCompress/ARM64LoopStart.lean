import SnappyProofs.FrameCompress.ARM64LoopState
import SnappyProofs.FrameCompress.ARM64EmptyBytes

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (prelude prelude_saved StackReadable StackSaved)

private theorem identifier_permissions_after_prelude (s : Invocation) (a : Addr) :
    (identifierMemory s).perm a = (prelude s.cpu).mem.perm a := by
  unfold identifierMemory
  rw [sized_permissions, write64_perm]

private theorem identifier_preserves_stack {s : Invocation} (entry : Entry s)
    (fits : 34 ≤ s.place.target.size) {i : Nat} (inside : i < 128) :
    (identifierMemory s).cells (stackFloor s.cpu + BitVec.ofNat 64 i) =
      (prelude s.cpu).mem.cells (stackFloor s.cpu + BitVec.ofNat 64 i) := by
  have apart (offset width : Nat) (below : offset + width ≤ 34) :
      ∀ j < width, stackFloor s.cpu + BitVec.ofNat 64 i ≠ targetOffset s.place offset + BitVec.ofNat 64 j := by
    intro j room
    rw [targetOffset_add]
    exact entry.frame_output (offset := offset + j) inside (by omega)
  unfold identifierMemory
  have hi : ∀ j < 2, stackFloor s.cpu + BitVec.ofNat 64 i ≠ s.place.target.base + 32#64 + BitVec.ofNat 64 j :=
    apart 32 2 (by decide)
  have lo : ∀ j < 8, stackFloor s.cpu + BitVec.ofNat 64 i ≠ s.place.target.base + 24#64 + BitVec.ofNat 64 j :=
    apart 24 8 (by decide)
  rw [sized_outside _ .H16 _ _ _ hi, write64_cells_outside _ _ _ _ lo]

theorem identifier_byte (s : Invocation) (i : Fin 10) :
    (identifierMemory s).read8 (s.place.target.base + 24#64 + BitVec.ofNat 64 i.val) =
      (EthLib.Networking.Snappy.streamIdentifier[i.val]'(by exact i.isLt)).toBitVec := by
  have within := i.isLt
  have apart (offset : Nat) (low : offset + 8 ≤ 24) :
      ∀ j < 8, s.place.target.base + 24#64 + BitVec.ofNat 64 i.val ≠
        s.place.target.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j := by
    intro j room same
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at same
    have h := congrArg BitVec.toNat ((BitVec.add_right_inj s.place.target.base).mp same)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  have known := empty_stream_byte s i
  unfold emptyOutputMemory at known
  rw [Memory.read8,
    write64_cells_outside _ _ _ _ (apart 16 (by decide)),
    write64_cells_outside _ _ _ _ (apart 8 (by decide))] at known
  exact known

theorem start_loop_observed {s : Invocation} (entry : Entry s) (enough : ¬rejected s.place) :
    ∃ ready count, LocalPath s.place.code count
      (Schedule.prefix s ++ Schedule.identifier s.place.code (s.place.target.base + 24#64)) s.cpu ready ∧ count ≤ 38 ∧
      LoopReady s ready 0 34 ∧ ready.mem = identifierMemory s := by
  obtain ⟨ready, _, path, bound, start⟩ := replay_starter_observed entry enough
  have size : 24 + SnappyReference.frameBound s.place.input.size ≤ s.place.outputCapacity :=
    Nat.le_of_not_gt (fun small => enough (.inr small))
  have pay : scratchBytes ≤ s.place.scratchCapacity :=
    Nat.le_of_not_gt (fun small => enough (.inl small))
  have ten : 10 ≤ SnappyReference.frameBound s.place.input.size := by
    unfold SnappyReference.frameBound
    rw [show EthLib.Networking.Snappy.streamIdentifier.length = 10 from rfl]
    omega
  have destinationFits : 34 ≤ s.place.target.size := by have := entry.capacityFits; omega
  have readStack : StackReadable ready.mem ready.sp := by
    intro i inside
    rw [start.mem, start.sp]
    apply readable_of_window (identifier_permissions_after_prelude s)
    · intro j room
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact identifier_preserves_stack entry destinationFits (i := i + j) (by omega)
    · exact prelude_read (entry.stackRead i inside)
  have saved : StackSaved s.cpu ready.mem := by
    intro i
    have fits : i.val < 12 := i.isLt
    rw [start.mem]
    refine (read64_eq_of_cells _ _ _ ?_).trans (prelude_saved s.cpu i)
    intro j room
    change (identifierMemory s).cells (stackFloor s.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j) =
      (prelude s.cpu).mem.cells (stackFloor s.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact identifier_preserves_stack entry destinationFits (i := 8 * i.val + j) (by omega)
  have keep : Protected s ready.mem := by
    rw [start.mem, identifierMemory]
    have old := entry.prologue_protected
    have region := entry.region_valid s.place.target (by simp)
    have first := old.store entry s.place.target region entry.targetSeparate 24 .X64 (by
      change 24 + 8 ≤ s.place.target.size
      omega) 0x50614e73000006ff#64
    exact first.store entry s.place.target region entry.targetSeparate 32 .H16 (by
      change 32 + 2 ≤ s.place.target.size
      omega) 0x5970#64
  refine ⟨ready, _, path, bound, ⟨start.pc, start.live, start.sp, start.input, start.size, start.scratch,
    start.target, start.pos, start.out, start.compressed, readStack, saved, keep, pay, Nat.zero_le _, ?_⟩, start.mem⟩
  rw [Nat.sub_zero]
  omega

theorem start_loop {s : Invocation} (entry : Entry s) (enough : ¬rejected s.place) :
    ∃ ready count trace, LocalPath s.place.code count trace s.cpu ready ∧ count ≤ 38 ∧
      LoopReady s ready 0 34 ∧ ready.mem = identifierMemory s := by
  obtain ⟨ready, count, path, bound, fields, memory⟩ := start_loop_observed entry enough
  exact ⟨ready, count, _, path, bound, fields, memory⟩

end Snappy.FrameCompress.ARM64
