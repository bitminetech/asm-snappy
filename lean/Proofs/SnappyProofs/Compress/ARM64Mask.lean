import SnappyProofs.Compress.ARM64Memory
import SnappyProofs.CompressBlock.ARM64Quarantine

namespace Snappy.Compress.ARM64

open Arm64
open Snappy.CompressBlock.ARM64
  (InExtent MemRefines PermissionsWithin maskMemory mask_canRead mask_canExec mask_canWrite mask_readPerm
    mask_permissions mask_refines quarantine quarantine_perm quarantine_canRead quarantine_marked
    quarantine_read8 quarantine_read64 quarantine_lazy allPerm_bytes allNoLazy_bytes)

def ExecByte (s : Invocation) (a : Addr) : Prop :=
  RegionByte (wrapperRegion s) a ∨ RegionByte (blockRegion s) a

def ReadByte (s : Invocation) (a : Addr) : Prop :=
  RegionByte (inputHeader s.place) a ∨ InExtent s.place.source.base s.place.input.size a ∨ RegionByte (frameRegion s) a ∨
  InExtent s.place.scratch.base 8 a ∨ InExtent s.place.target.base 8 a ∨
    CapacityByte s.place.scratch s.place.scratchCapacity a

def ScratchByte (s : Invocation) (a : Addr) : Prop := CapacityByte s.place.scratch s.place.scratchCapacity a

noncomputable def maskedMemory (s : Invocation) : Memory :=
  maskMemory s.cpu.mem (ReadByte s) (WritableByte s) (ExecByte s)

noncomputable def scopedMemory (s : Invocation) : Memory :=
  quarantine (maskedMemory s) (ScratchByte s)

noncomputable def scopedInvocation (s : Invocation) : Invocation := ⟨s.place, s.cpu.setMem (scopedMemory s)⟩

theorem scoped_permissions (s : Invocation) : PermissionsWithin (scopedMemory s)
    (ReadByte s) (WritableByte s) (ExecByte s) :=
  (mask_permissions s.cpu.mem (ReadByte s) (WritableByte s) (ExecByte s)).ofPerm
    (quarantine_perm (maskedMemory s) (ScratchByte s))

theorem scoped_refines (s : Invocation) : MemRefines (scopedMemory s) s.cpu.mem := by
  have mask : MemRefines (maskedMemory s) s.cpu.mem :=
    mask_refines s.cpu.mem (ReadByte s) (WritableByte s) (ExecByte s)
  refine ⟨?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · intro a read
    exact mask.read a (by simpa only [scopedMemory, quarantine_perm] using read)
  · intro a write
    exact mask.write a (by simpa only [scopedMemory, quarantine_perm] using write)
  · intro a execute
    exact mask.exec a (by simpa only [scopedMemory, quarantine_perm] using execute)
  · intro a read live
    apply mask.stable a (by simpa only [scopedMemory, quarantine_perm] using read)
    classical
    by_cases scratch : ScratchByte s a
    · have quarantine := quarantine_marked (maskedMemory s) (ScratchByte s) a
        (by simpa only [scopedMemory, quarantine_perm] using read) scratch
      rw [scopedMemory, quarantine] at live
      contradiction
    · exact (quarantine_lazy (maskedMemory s) (ScratchByte s) a scratch).symm.trans live

theorem scope_read {s : Invocation} {a : Addr} {n : Nat}
    (original : s.cpu.mem.canRead a n = true)
    (allows : ∀ i < n, ReadByte s (a + BitVec.ofNat 64 i))
    (clear : ∀ i < n, ¬ ScratchByte s (a + BitVec.ofNat 64 i)) :
    (scopedMemory s).canRead a n = true :=
  quarantine_canRead (mask_canRead original allows) clear

private theorem masked_writes {s : Invocation} {a : Addr} {n : Nat}
    (original : s.cpu.mem.canWrite a n = true)
    (allows : ∀ i < n, WritableByte s (a + BitVec.ofNat 64 i)) :
    (scopedMemory s).canWrite a n = true :=
  (SnappyProofs.ARM64Memory.allPerm_eq (quarantine_perm _ _) _ _ _).trans (mask_canWrite original allows)

private theorem masked_exec {s : Invocation} {a : Addr} {n : Nat}
    (original : s.cpu.mem.canExec a n = true)
    (allows : ∀ i < n, ExecByte s (a + BitVec.ofNat 64 i)) :
    (scopedMemory s).canExec a n = true :=
  (SnappyProofs.ARM64Memory.allPerm_eq (quarantine_perm _ _) _ _ _).trans (mask_canExec original allows)

private theorem read32_scoped (s : Invocation) (a : Addr) : (scopedMemory s).read32 a = s.cpu.mem.read32 a := rfl

theorem Entry.scoped_entry {s : Invocation} (entry : Entry s) : Entry (scopedInvocation s) := by
  refine ⟨entry.running, ?_, ?_, entry.stackAligned, entry.frameAboveZero, entry.returnOutside,
    entry.mapped, entry.codeSeparate, entry.stackSeparate, entry.scratchSeparate, entry.outputSeparate,
    entry.inputArgument, entry.scratchArgument, entry.outputArgument, ?_, ?_, entry.scratchHeaderSpace,
    entry.outputHeaderSpace, ?_, ?_, entry.sourcePointer, entry.sourceCount, entry.scratchCount, entry.targetCount,
    entry.inputFits, entry.scratchBelowTop, entry.scratchFits, entry.capacityFits, ?_, entry.sourceData, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨aligned, executable, word⟩ := entry.wrappers i
    refine ⟨aligned, masked_exec executable (fun j inside => .inl ?_), (read32_scoped _ _).trans word⟩
    have fits := i.isLt
    exact RegionByte.nested (offset := 4 * i.val) (width := 4) (by unfold wrapperRegion; dsimp; omega) inside
  · intro i
    obtain ⟨aligned, executable, word⟩ := entry.blocks i
    refine ⟨aligned, masked_exec executable (fun j inside => .inr ?_), (read32_scoped _ _).trans word⟩
    have fits := i.isLt
    exact RegionByte.nested (offset := 4 * i.val) (width := 4) (by unfold blockRegion; dsimp; omega) inside
  · apply scope_read (s := s) entry.offsetReadable
    · intro i hi
      exact .inl (RegionByte.nested (r := inputHeader s.place) (offset := 8)
        (by change 8 + 8 ≤ 24; decide) hi)
    · intro i hi scratch
      have region := RegionByte.nested (r := inputHeader s.place) (offset := 8)
        (by change 8 + 8 ≤ 24; decide) hi
      exact entry.borrow_immutable (by simp [borrowed]) region (.inr (.inl scratch))
  · apply scope_read (s := s) entry.countReadable
    · intro i hi
      exact .inl (RegionByte.nested (r := inputHeader s.place) (offset := 16)
        (by change 16 + 8 ≤ 24; decide) hi)
    · intro i hi scratch
      have region := RegionByte.nested (r := inputHeader s.place) (offset := 16)
        (by change 16 + 8 ≤ 24; decide) hi
      exact entry.borrow_immutable (by simp [borrowed]) region (.inr (.inl scratch))
  · exact scope_read (s := s) entry.scratchHeader
      (fun i hi => .inr (.inr (.inr (.inl ⟨i, hi, rfl⟩))))
      (fun i hi scratch => entry.scratchHeader_immutable ⟨i, hi, rfl⟩ (.inr (.inl scratch)))
  · exact scope_read (s := s) entry.targetHeader
      (fun i hi => .inr (.inr (.inr (.inr (.inl ⟨i, hi, rfl⟩)))))
      (fun i hi scratch => entry.targetHeader_immutable ⟨i, hi, rfl⟩ (.inr (.inl scratch)))
  · intro off width fits
    change off + width ≤ s.place.input.size at fits
    apply scope_read (s := s) (entry.sourceRead off width fits)
    · intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact .inr (.inl ⟨off + i, by omega, rfl⟩)
    · intro i hi scratch
      exact entry.borrow_immutable (by simp [borrowed])
        (RegionByte.nested (Nat.le_trans fits entry.inputFits) hi) (.inr (.inl scratch))
  · exact (SnappyProofs.ARM64Memory.allPerm_eq (quarantine_perm _ _) _ _ _).trans
      (mask_readPerm entry.scratchRead fun i hi => by
        by_cases header : i < 8
        · exact .inr (.inr (.inr (.inl ⟨i, header, rfl⟩)))
        · exact .inr (.inr (.inr (.inr (.inr ⟨i, by omega, hi, rfl⟩)))))
  · intro off width after fits
    exact masked_writes (entry.scratchWrite off width after fits)
      (fun i hi => .inr (.inl (CapacityByte.nested after fits hi)))
  · intro off width after fits
    exact masked_writes (entry.outputWrite off width after fits)
      (fun i hi => .inr (.inr (CapacityByte.nested after fits hi)))
  · intro off fits
    exact masked_writes (entry.stackWrite off fits) (stack_store_grant fits)
  · intro off fits
    apply scope_read (s := s) (entry.stackRead off fits)
    · intro i hi
      exact .inr (.inr (.inl (RegionByte.nested fits hi)))
    · intro i hi scratch
      exact RegionByte.separate entry.frame_valid entry.scratch_valid (entry.stackSeparate _ (by simp))
        (RegionByte.nested fits hi) (CapacityByte.inRegion entry.scratchFits scratch)

end Snappy.Compress.ARM64
