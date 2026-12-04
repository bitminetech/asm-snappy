import SnappyProofs.FrameCompress.ARM64Start
import SnappyProofs.FrameCompress.ARM64Refusal
import SnappyProofs.FrameCompress.ARM64Publish
import SnappyProofs.FrameCompress.ARM64ChunkGate
import SnappyProofs.FrameCompress.EthLibStream

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64
  (prelude stackBase epilogue epilogue_stack epilogue_link epilogue_registers prelude_saved
    prelude_stack_stores storeStack_permissions stackRegisters StackSaved StackReadable)

def emptyOutputMemory (s : Invocation) : Memory :=
  ((identifierMemory s).write64 (s.place.target.base + 8#64) 24#64).write64
    (s.place.target.base + 16#64) 10#64

theorem identifierPermissions (s : Invocation) (a : Addr) :
    (identifierMemory s).perm a = s.cpu.mem.perm a := by
  unfold identifierMemory
  rw [sized_permissions, write64_perm, prelude_stack_stores, storeStack_permissions]

theorem emptyOutputPermissions (s : Invocation) (a : Addr) :
    (emptyOutputMemory s).perm a = s.cpu.mem.perm a := by
  unfold emptyOutputMemory
  rw [write64_perm, write64_perm, identifierPermissions]

private theorem empty_after_prelude_permissions (s : Invocation) (a : Addr) :
    (emptyOutputMemory s).perm a = (prelude s.cpu).mem.perm a := by
  unfold emptyOutputMemory identifierMemory
  rw [write64_perm, write64_perm, sized_permissions, write64_perm]

private theorem emptyStackCell {s : Invocation} (entry : Entry s) (fits : 34 ≤ s.place.target.size)
    {offset : Nat} (localSlot : offset < 128) :
    (emptyOutputMemory s).cells (stackFloor s.cpu + BitVec.ofNat 64 offset) =
      (prelude s.cpu).mem.cells (stackFloor s.cpu + BitVec.ofNat 64 offset) := by
  generalize h : stackFloor s.cpu + BitVec.ofNat 64 offset = a
  have disjoint (start width : Nat) (room : start + width ≤ 34) :
      ∀ i < width, a ≠ s.place.target.base + BitVec.ofNat 64 start + BitVec.ofNat 64 i := by
    intro i within
    rw [← h, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.frame_output localSlot (by omega)
  unfold emptyOutputMemory identifierMemory
  rw [write64_cells_outside _ _ _ _ (disjoint 16 8 (by decide)),
    write64_cells_outside _ _ _ _ (disjoint 8 8 (by decide)),
    sized_outside _ .H16 _ _ _ (disjoint 32 2 (by decide)),
    write64_cells_outside _ _ _ _ (disjoint 24 8 (by decide))]

private theorem emptySaved {s : Invocation} (entry : Entry s) (fits : 34 ≤ s.place.target.size) :
    StackSaved s.cpu (emptyOutputMemory s) := by
  intro index
  have h : index.val < 12 := index.isLt
  have saved := prelude_saved s.cpu index
  refine (read64_eq_of_cells _ _ _ ?_).trans saved
  intro i within
  change (emptyOutputMemory s).cells (stackFloor s.cpu + BitVec.ofNat 64 (8 * index.val) + BitVec.ofNat 64 i) =
    (prelude s.cpu).mem.cells (stackFloor s.cpu + BitVec.ofNat 64 (8 * index.val) + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact emptyStackCell entry fits (offset := 8 * index.val + i) (by omega)

theorem emptyStreamEncoding :
    SnappyReference.frameEncoding ([] : List UInt8).toByteArray EthLib.Networking.Snappy.streamIdentifier.toByteArray := by
  have theoremProof := Snappy.FrameCompress.EncodedChunks.frame_encoding Snappy.FrameCompress.EncodedChunks.empty
  simpa only [List.append_nil] using theoremProof

structure EmptyExecution (initial : Invocation) (finish : State) : Prop where
  ret : finish.pc = initial.cpu.readReg64 .lr
  status : finish.readReg64 .x0 = 0
  sp : finish.sp = initial.cpu.sp
  preserved : ∀ i : Fin stackRegisters.length, finish.readReg64 stackRegisters[i] = initial.cpu.readReg64 stackRegisters[i]
  mem : finish.mem = emptyOutputMemory initial
  live : finish.status = .Running

set_option maxHeartbeats 7000000 in
theorem replay_empty {s : Invocation} (entry : Entry s) (enough : ¬rejected s.place)
    (empty : s.place.input.size = 0) :
    ∃ finish count trace, LocalPath s.place.code count trace s.cpu finish ∧
      count ≤ 53 ∧ EmptyExecution s finish := by
  obtain ⟨ready, _, _, started, bound, start⟩ := replay_starter entry enough
  obtain ⟨body, _, checked, pc, _, memory, stack, live, regs⟩ :=
    replay_chunk_gate start.code start.live start.pc
  have test : (ready.readReg64 .x20).toNat ≤ (ready.readReg64 .x23).toNat := by
    rw [start.size, empty]
    exact Nat.zero_le _
  simp only [test, ite_true] at checked pc
  have output : body.readReg64 .x22 = s.place.target.base := (regs 22 (by decide) (by decide)).trans start.target
  have cursor : body.readReg64 .x24 = s.place.target.base + 34#64 := (regs 24 (by decide) (by decide)).trans start.out
  have len : framedLengthWord body = 10#64 := by
    rw [framedLengthWord, output, cursor]
    bv_omega
  have previousMemory : body.mem = identifierMemory s := memory.trans start.mem
  have published : publishedMemory body = emptyOutputMemory s := by
    rw [publishedMemory, output, len, previousMemory, emptyOutputMemory]
  have capacity : 34 ≤ s.place.outputCapacity := by
    have large : 24 + SnappyReference.frameBound s.place.input.size ≤ s.place.outputCapacity :=
      Nat.le_of_not_gt (fun small => enough (Or.inr small))
    rw [empty] at large
    exact large
  have fits : 34 ≤ s.place.target.size := Nat.le_trans capacity entry.capacityFits
  have writable : body.mem.canWrite s.place.target.base s.place.outputCapacity = true := by
    rw [previousMemory]
    unfold Memory.canWrite
    rw [allPerm_eq (identifierPermissions s)]
    exact entry.outputWrite
  have lo : body.mem.canWrite (body.readReg64 .x22 + 8#64) 8 = true := by
    rw [output]
    exact canWrite_slice writable 8 8 (by omega)
  have hi : body.mem.canWrite (body.readReg64 .x22 + 16#64) 8 = true := by
    rw [output]
    exact canWrite_slice writable 16 8 (by omega)
  have bodyCode : Loaded s.place.code body.mem := memory ▸ start.code
  have finalCode : Loaded s.place.code (publishedMemory body) := by
    rw [publishedMemory, output]
    apply (bodyCode.write64 _ _ _).write64
    · intro site lane inside i within
      change _ ≠ s.place.target.base + BitVec.ofNat 64 16 + BitVec.ofNat 64 i
      rw [BitVec.add_assoc s.place.target.base, ← BitVec.ofNat_add]
      exact entry.output_code site (offset := 16 + i) inside (by omega)
    · intro site lane inside i within
      change _ ≠ s.place.target.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 i
      rw [BitVec.add_assoc s.place.target.base, ← BitVec.ofNat_add]
      exact entry.output_code site (offset := 8 + i) inside (by omega)
  obtain ⟨beforeReturn, _, wrote, atExit, finalMemory, ok, returnsStack, returnsLive⟩ :=
    replay_publish bodyCode (live.trans start.live) pc lo hi finalCode
  have mem : beforeReturn.mem = emptyOutputMemory s := finalMemory.trans published
  have sp : beforeReturn.sp = stackFloor s.cpu := returnsStack.trans (stack.trans start.sp)
  have live : beforeReturn.status = .Running := returnsLive.trans (live.trans start.live)
  have readable : StackReadable beforeReturn.mem beforeReturn.sp := by
    intro i within
    rw [mem, sp]
    apply readable_of_window (empty_after_prelude_permissions s)
    · intro j lane
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact emptyStackCell entry fits (by omega)
    · exact prelude_read (entry.stackRead i within)
  have code : Loaded s.place.code beforeReturn.mem := finalMemory ▸ finalCode
  obtain ⟨_, restored⟩ := returnFromFrame code live atExit (entry.frame_sp_aligned sp) readable
  have restoredFields := Snappy.GetUncompressedLength.ARM64.epilogue_unchanged_fields beforeReturn
  have saved : StackSaved s.cpu beforeReturn.mem := mem ▸ emptySaved entry fits
  exact ⟨_, _, _, ((started.append checked).append wrote).append restored, by omega,
    ⟨epilogue_link sp saved, restoredFields.2.2.1.trans ok, epilogue_stack sp,
      epilogue_registers sp saved, restoredFields.1.trans mem, restoredFields.2.1.trans live⟩⟩

end Snappy.FrameCompress.ARM64
