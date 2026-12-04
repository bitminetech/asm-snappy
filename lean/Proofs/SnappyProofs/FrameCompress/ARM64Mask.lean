import SnappyProofs.FrameCompress.ARM64Expected
import SnappyProofs.FrameCompress.ARM64Callees
import EthLib.Base.Proofs.ByteList
import SnappyProofs.CompressBlock.ARM64Mask

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.CompressBlock.ARM64
  (maskMemory mask_read8 mask_read32 mask_read64 mask_canRead mask_canWrite mask_canExec mask_readPerm
    mask_refines mask_permissions MemRefines PermissionsWithin)

def allowedExec (s : Invocation) (a : Addr) : Prop :=
  fetches s a ∨ offsetByte (s.cpu.readReg64 .lr) 4 a

noncomputable def masked (s : Invocation) : Invocation :=
  ⟨s.place, s.cpu.setMem (maskMemory s.cpu.mem (reads s) (writes s) (allowedExec s))⟩

theorem masked_permissions (s : Invocation) :
    PermissionsWithin (masked s).cpu.mem (reads s) (writes s) (allowedExec s) :=
  mask_permissions _ _ _ _

theorem masked_refines (s : Invocation) :
    MemRefines (masked s).cpu.mem s.cpu.mem :=
  mask_refines _ _ _ _

private theorem maskLocalRead (s : Invocation) {address : Addr} {width : Nat}
    (permission : s.cpu.mem.canRead address width = true) (inside : ∀ i < width, reads s (address + BitVec.ofNat 64 i)) :
    (masked s).cpu.mem.canRead address width = true :=
  mask_canRead permission inside

private theorem maskLocalExec (s : Invocation) {address : Addr} {width : Nat}
    (permission : s.cpu.mem.canExec address width = true)
    (inside : ∀ i < width, allowedExec s (address + BitVec.ofNat 64 i)) :
    (masked s).cpu.mem.canExec address width = true :=
  mask_canExec permission inside

private theorem mask_code_word (s : Invocation) (r : Snappy.ReadLength.ARM64.Region)
    (member : r ∈ executable s.place) (offset : Nat) (fit : offset + 4 ≤ r.size)
    (permission : s.cpu.mem.canExec (r.base + BitVec.ofNat 64 offset) 4 = true) :
    (masked s).cpu.mem.canExec (r.base + BitVec.ofNat 64 offset) 4 = true := by
  apply maskLocalExec s permission
  intro i known
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Or.inl ⟨r, member, offset + i, by omega, rfl⟩

theorem Entry.masked {s : Invocation} (entry : Entry s) : Entry (masked s) := by
  refine ⟨entry.running, entry.pc, ?_, entry.stackAligned, entry.frameAboveZero, entry.linkAligned, ?_,
    entry.linkOutside, entry.mapped, entry.stackSeparate, entry.scratchSeparate, entry.targetSeparate,
    entry.inputArgument, entry.scratchArgument, entry.targetArgument, entry.scratchAligned, entry.headerAligned,
    entry.targetAligned, ?_, ?_, entry.scratchHeaderSpace, entry.targetHeaderSpace, ?_, ?_,
    entry.sourcePointer, entry.sourceCount, entry.scratchCount, entry.targetCount, entry.inputFits,
    entry.scratchFits, entry.capacityFits, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro site
    have h := entry.image site
    have position : site.val < 120 := site.isLt
    exact ⟨h.1, mask_code_word s (wrapperRegion s.place) (by simp [executable]) (4 * site.val)
      (by change 4 * site.val + 4 ≤ 480; omega) h.2.1, h.2.2⟩
  · exact maskLocalExec s entry.linkExecutable (fun i hi => .inr ⟨i, hi, rfl⟩)
  · apply maskLocalRead s entry.offsetReadable
    intro i inside
    rw [BitVec.add_assoc]
    change reads s (s.place.sourceHeader + (BitVec.ofNat 64 8 + BitVec.ofNat 64 i))
    rw [← BitVec.ofNat_add]
    exact .inl ⟨8 + i, by change 8 + i < 24; omega, rfl⟩
  · apply maskLocalRead s entry.countReadable
    intro i inside
    rw [BitVec.add_assoc]
    change reads s (s.place.sourceHeader + (BitVec.ofNat 64 16 + BitVec.ofNat 64 i))
    rw [← BitVec.ofNat_add]
    exact .inl ⟨16 + i, by change 16 + i < 24; omega, rfl⟩
  · exact maskLocalRead s entry.scratchHeader (fun i hi => .inr (.inr (.inr (.inl ⟨i, hi, rfl⟩))))
  · exact maskLocalRead s entry.targetHeader (fun i hi => .inr (.inr (.inr (.inr (.inr (.inl ⟨i, hi, rfl⟩))))))
  · intro index b has
    have data := entry.data index b has
    have bound : index < s.place.input.size := by
      have f : index < s.place.input.toList.length := (List.getElem?_eq_some_iff.mp has).choose
      simpa only [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data] using f
    refine ⟨maskLocalRead s data.1 ?_, data.2⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    exact .inr (.inl ⟨index, bound, rfl⟩)
  · exact mask_readPerm entry.scratchRead (fun i hi => .inr (.inr (.inr (.inr (.inl ⟨i, hi, rfl⟩)))))
  · exact mask_canWrite entry.scratchWrite (fun i hi => .inr (.inl ⟨i, hi, rfl⟩))
  · exact mask_canWrite entry.outputWrite (fun i hi => .inr (.inr ⟨i, hi, rfl⟩))
  · intro offset fits
    apply mask_canWrite (entry.stackWrite offset fits)
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .inl ⟨offset + i, by change offset + i < 128; omega, rfl⟩
  · intro offset fits
    apply maskLocalRead s (entry.stackRead offset fits)
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨offset + i, by change offset + i < 128; omega, rfl⟩)))))

theorem CalleeImages.masked {s : Invocation} (images : CalleeImages s.place s.cpu.mem) :
    CalleeImages s.place (masked s).cpu.mem := by
  constructor
  · constructor
    · intro site
      have h := images.crc.code site
      have position : site.val < 20 := site.isLt
      exact ⟨h.1, mask_code_word s (crcRegion s.place) (by simp [executable]) (4 * site.val)
        (by change 4 * site.val + 4 ≤ 80; omega) h.2.1, h.2.2⟩
    · intro site
      have h := images.crc.table site
      have position := site.isLt
      refine ⟨h.1, maskLocalRead s h.2.1 ?_, h.2.2⟩
      intro i hi
      rw [BitVec.ofNat_add, ← BitVec.add_assoc (crcBase s.place.code), crc_table_base,
        BitVec.add_assoc (s.place.code + 1056#64), ← BitVec.ofNat_add]
      exact .inr (.inr (.inl ⟨4 * site.val + i, by change 4 * site.val + i < 1024; omega, rfl⟩))
  · intro site
    have h := images.block site
    have position : site.val < 206 := site.isLt
    exact ⟨h.1, mask_code_word s (blockRegion s.place) (by simp [executable]) (4 * site.val)
      (by change 4 * site.val + 4 ≤ 824; omega) h.2.1, h.2.2⟩

end Snappy.FrameCompress.ARM64
