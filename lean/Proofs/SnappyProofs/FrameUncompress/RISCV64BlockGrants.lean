import SnappyProofs.FrameUncompress.RISCV64BlockLayout

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree containsSubregion)
open Snappy.UncompressBlock.RISCV64 (PermissionsPreserved)

theorem blockPermissions {start : Invocation} (cursor : Cursor start) {memory : Memory}
    (held : PermissionsPreserved cursor.memory memory) : PermissionsAgree start.memory memory :=
  ⟨fun a n h => held.1 a n (cursor.readable a n h),
   fun a n => (held.2.1 a n).trans (cursor.grantsStable.2.1 a n),
   fun a n => (held.2.2 a n).trans (cursor.grantsStable.2.2 a n)⟩

theorem blockGrants {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {src size dst len : Nat} (ready : BlockReady start cursor src size dst len) :
    Snappy.UncompressBlock.RISCV64.Grants (blockInvocation cursor src size dst len) := by
  let p := start.place
  let child := blockPlacement p src size dst len
  have geo := blockGeometry entry ready
  have frame : p.frame ∈ p.mutable := by simp [p, Placement.mutable]
  have output : p.outputBytes ∈ p.mutable := by simp [p, Placement.mutable]
  have source : p.encoded ∈ p.borrowed := by simp [p, Placement.borrowed]
  have code : p.blockCode ∈ p.codeRegions := by simp [p, Placement.codeRegions]
  have valid : p.blockCode.valid := by
    let extent : Region := ⟨blockBase p.code, 304⟩
    have actual := entryExecutable entry (region := extent) (by simp [extent, p, Placement.executable])
    change (blockBase p.code).toNat + 304 ≤ 2^64 at actual
    change (blockBase p.code).toNat + 302 ≤ 2^64
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro machine memory address width stable perms permission align
    have alignment : ByteAligned address width := align.elim .inl (fun wp => .inr (.inr wp))
    have read : Within (p.borrowed ++ p.mutable) address width := by
      change child.sourceHeader.contains address width ∨ child.outputHeader.contains address width ∨
        child.source.contains address width ∨ child.output.contains address width at permission
      rcases permission with a | a | a | a
      · exact ⟨p.frame, List.mem_append_right _ frame, containsSubregion geo.sourceHeader a⟩
      · exact ⟨p.frame, List.mem_append_right _ frame, containsSubregion geo.outputHeader a⟩
      · exact ⟨p.encoded, List.mem_append_left _ source, containsSubregion geo.source a⟩
      · exact ⟨p.outputBytes, List.mem_append_right _ output, containsSubregion geo.output a⟩
    exact entry.grants.read machine memory address width (cursor.system.trans stable) (blockPermissions cursor perms) read alignment
  · intro machine memory address stable perms permission
    have write : Within p.mutable address 1 := ⟨p.outputBytes, output, containsSubregion geo.output permission⟩
    exact entry.grants.write machine memory address 1 (cursor.system.trans stable) (blockPermissions cursor perms) write (.inl rfl)
  · intro machine memory offset stable perms ram bound even
    have inside : p.blockCode.contains (blockBase p.code + BitVec.ofNat 64 offset) 1 :=
      containsOffset valid (offset := offset) (width := 1) (by change _ ≤ 302; omega) (by decide)
    exact entry.grants.fetch machine memory _ (cursor.system.trans stable) (blockPermissions cursor perms) ram
      ⟨p.blockCode, code, inside⟩ (blockHalfAligned entry even)

end Snappy.FrameUncompress.RISCV64
