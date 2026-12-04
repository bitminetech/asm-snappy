import SnappyProofs.CompressBlock.ARM64ResumeProbe
import SnappyProofs.CompressBlock.ARM64ProbeLayout

namespace Snappy.CompressBlock.ARM64
open Arm64

private theorem lookup_previous (s : State) :
    previousSlot s = slotAddress (s.readReg64 .x1) (previousHash s).toNat := rfl

private theorem lookup_current (s : State) :
    currentSlot s = slotAddress (s.readReg64 .x1) (currentHash s).toNat := rfl

private theorem current_offset (s : State) (positive : 0 < (s.readReg64 .x10).toNat) :
    (s.readReg64 .x10 - 1).toNat = (s.readReg64 .x10).toNat - 1 := by
  have bound : (1 : Addr).toNat ≤ (s.readReg64 .x10).toNat := positive
  exact BitVec.toNat_sub_of_le bound

private theorem previous_write (s : State) (positive : 0 < (s.readReg64 .x10).toNat) :
    previousStore s = s.mem.write16 (slotAddress (s.readReg64 .x1) (previousHash s).toNat)
      (BitVec.ofNat 16 ((s.readReg64 .x10).toNat - 1)) := by
  unfold previousStore
  rw [lookup_previous, ← current_offset s positive, BitVec.ofNat_toNat]

private theorem current_write (s : State) :
    resumeMemory s = (previousStore s).write16 (slotAddress (s.readReg64 .x1) (currentHash s).toNat)
      (BitVec.ofNat 16 (s.readReg64 .x10).toNat) := by
  unfold resumeMemory
  rw [lookup_current, BitVec.ofNat_toNat]

/-- The immediate re-probe's grants and predecessor updates follow from
the same layout as the scan plus the admitted enclosing word. -/
theorem resume_layout {base : Addr} {s : State} {level : Nat}
    (levelFits : level ≤ 6) (shift : (s.readReg32 .x6).toNat = tableShift level)
    (positive : 0 < (s.readReg64 .x10).toNat)
    (bounded : (s.readReg64 .x4).toNat ≤ 65536)
    (inside : (s.readReg64 .x10).toNat + 7 ≤ (s.readReg64 .x4).toNat)
    (windowRead : s.mem.canRead (resumeWindow s) 8 = true)
    (layout : ProbeLayout base s.mem (s.readReg64 .x3) (s.readReg64 .x1)
      (s.readReg64 .x4).toNat (tableCapacity level))
    (table : PriorTable s.mem (s.readReg64 .x1) (tableCapacity level) (s.readReg64 .x10).toNat) :
    ResumeAccess base s ∧ (resumeCandidate s).toNat < (s.readReg64 .x10).toNat ∧
      PriorTable (resumeMemory s) (s.readReg64 .x1) (tableCapacity level) ((s.readReg64 .x10).toNat + 1) ∧
      ProbeLayout base (resumeMemory s) (s.readReg64 .x3) (s.readReg64 .x1)
        (s.readReg64 .x4).toNat (tableCapacity level) ∧
      (resumeNextHash s).toNat < tableCapacity level := by
  have hashFit (word : BitVec 32) :
      ((hashIndex word (s.readReg32 .x6).toNat).zeroExtend 64).toNat < tableCapacity level := by
    rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), shift]
    exact hashIndex_bounded _ levelFits
  have oldHash : (previousHash s).toNat < tableCapacity level := hashFit _
  have newHash : (currentHash s).toNat < tableCapacity level := hashFit _
  have firstLayout : ProbeLayout base (previousStore s) (s.readReg64 .x3) (s.readReg64 .x1)
      (s.readReg64 .x4).toNat (tableCapacity level) := by
    rw [previous_write s positive]
    exact layout.afterHalf _ _
  have bothLayout : ProbeLayout base (resumeMemory s) (s.readReg64 .x3) (s.readReg64 .x1)
      (s.readReg64 .x4).toNat (tableCapacity level) := by
    rw [current_write]
    exact firstLayout.afterHalf _ _
  have formerTable : PriorTable (previousStore s) (s.readReg64 .x1)
      (tableCapacity level) (s.readReg64 .x10).toNat := by
    rw [previous_write s positive]
    exact replace_prior table (tableCapacity_bounds levelFits).2 oldHash (by omega) (by omega)
  have prior : (resumeCandidate s).toNat < (s.readReg64 .x10).toNat := by
    unfold resumeCandidate
    rw [BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 64), lookup_current]
    exact formerTable _ newHash
  have table' : PriorTable (resumeMemory s) (s.readReg64 .x1) (tableCapacity level)
      ((s.readReg64 .x10).toNat + 1) := by
    rw [current_write]
    exact update_prior formerTable (tableCapacity_bounds levelFits).2 newHash (by omega) (by omega)
  refine ⟨⟨windowRead, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, prior, table', bothLayout, hashFit _⟩
  · rw [lookup_previous]
    exact layout.slotWrite _ oldHash
  · rw [lookup_current]
    exact firstLayout.slotRead _ newHash
  · rw [lookup_current]
    exact firstLayout.slotWrite _ newHash
  · have read := bothLayout.sourceRead (resumeCandidate s).toNat (by omega)
    rw [BitVec.ofNat_toNat] at read
    exact read
  · rw [lookup_previous]
    have code := layout.codeSafe _ oldHash 0 (by decide)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using code
  · rw [lookup_previous]
    exact layout.codeSafe _ oldHash 1 (by decide)
  · rw [lookup_current]
    have code := layout.codeSafe _ newHash 0 (by decide)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using code
  · rw [lookup_current]
    exact layout.codeSafe _ newHash 1 (by decide)

end Snappy.CompressBlock.ARM64
