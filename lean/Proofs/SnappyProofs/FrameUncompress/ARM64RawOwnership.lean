import SnappyProofs.FrameUncompress.ARM64RawChunk

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (containsOffset)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

structure CopyWindows (origin : Invocation) (src dst : Addr) (n : Nat) : Prop where
  source : ∀ i width, 0 < width → i + width ≤ n →
    (dataRegion origin).contains ⟨src + BitVec.ofNat 64 i, width⟩
  target : ∀ i width, 0 < width → i + width ≤ n →
    (outputRegion origin).contains ⟨dst + BitVec.ofNat 64 i, width⟩

theorem windowsOfSlices {origin : Invocation} {s : State} {source target : Nat}
    (entry : Entry origin) (slices : ChunkSlices origin s source target) :
    CopyWindows origin (s.readReg64 .x12) (s.readReg64 .x9) (copyLength s) := by
  constructor
  · intro i width positive room
    rw [slices.input, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply containsOffset (entry.valid _ (by simp [borrowedRegions])) (i := source + i) _ positive
    change source + i + width ≤ origin.bytes.size
    have fits := slices.sourceFits
    omega
  · intro i width positive room
    rw [slices.output, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply containsOffset (entry.valid _ (by simp [mutableRegions])) (i := target + i) _ positive
    have fits := slices.targetFits
    omega

private theorem transferGrants {origin : Invocation} {src dst : Addr} {n i : Nat} (windows : CopyWindows origin src dst n)
    (wide : Bool) (fits : i + transferBytes wide ≤ n) :
    DataGrants origin (rawTransferTrace origin.code (src + BitVec.ofNat 64 i) (dst + BitVec.ofNat 64 i) wide) := by
  have width : 0 < transferBytes wide := by cases wide <;> decide
  have load : DataGrants origin [⟨.read, src + BitVec.ofNat 64 i, transferBytes wide⟩] := by
    intro event observed
    obtain rfl := List.mem_singleton.mp observed
    constructor
    · intro _
      exact .inl ⟨dataRegion origin, by simp [borrowedRegions], windows.source _ _ width fits⟩
    · intro impossible
      cases impossible
  have store : DataGrants origin [⟨.write, dst + BitVec.ofNat 64 i, transferBytes wide⟩] := by
    intro event observed
    obtain rfl := List.mem_singleton.mp observed
    constructor
    · intro impossible
      cases impossible
    · intro _
      exact ⟨outputRegion origin, by simp [mutableRegions], windows.target _ _ width fits⟩
  unfold rawTransferTrace
  exact ((((DataGrants.fetch _ _).append load).append (DataGrants.fetch _ _)).append store).append
    (DataGrants.fetch _ _)

private theorem tailGrants {origin : Invocation} {src dst : Addr} {n : Nat} (windows : CopyWindows origin src dst n)
    (remaining done : Nat) (fits : done + remaining ≤ n) :
    DataGrants origin (rawTailTrace origin.code src dst done remaining) := by
  induction remaining generalizing done with
  | zero => exact DataGrants.fetch _ _
  | succ r ih =>
    rw [rawTailTrace]
    refine (DataGrants.fetch _ _).append ((transferGrants windows false ?_).append (ih (done + 1) (by omega)))
    change done + 1 ≤ n
    omega

theorem wideGrants {origin : Invocation} {src dst : Addr} {n : Nat} (windows : CopyWindows origin src dst n)
    (remaining done : Nat) (fits : done + remaining ≤ n) :
    DataGrants origin (rawWideTrace origin.code src dst done remaining) := by
  induction remaining using Nat.strongRecOn generalizing done with
  | ind r ih =>
    rw [rawWideTrace]
    apply (DataGrants.fetch _ _).append
    by_cases short : r < 8
    · rw [ite_eq_left short]
      exact tailGrants windows r done fits
    · rw [ite_eq_right short]
      refine (transferGrants windows true ?_).append (ih (r - 8) (by omega) (done + 8) (by omega))
      change done + 8 ≤ n
      omega

theorem rawChunkOwned {origin : Invocation} {s final : State} {source target : Nat} {trace earlier : List Access}
    (entry : Entry origin) (slices : ChunkSlices origin s source target)
    (result : RawChunkResult origin s final source trace) : Owned origin earlier trace := by
  obtain ⟨rows, execution, rfl⟩ := result.rows
  apply nativeGrantsOwned entry execution _ earlier
  unfold NativeGrants
  rw [result.schedule]
  exact (wideGrants (windowsOfSlices entry slices) (copyLength s) 0 (by simp)).append (DataGrants.fetch _ _)

end Snappy.FrameUncompress.ARM64
