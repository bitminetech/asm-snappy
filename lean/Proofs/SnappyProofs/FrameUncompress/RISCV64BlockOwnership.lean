import SnappyProofs.FrameUncompress.RISCV64LocalGrants
import SnappyProofs.FrameUncompress.RISCV64BlockRun

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region)
open Snappy.GetUncompressedLength.RISCV64 (containedAt containsSubregion)
open Snappy.UncompressBlock.RISCV64 (Covers InFootprint BorrowedByte publicSchedule)

theorem blockTraceOwned {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {src size dst len : Nat} (ready : BlockReady start cursor src size dst len) (history : List Event)
    (desc : ∀ address, (⟨stackSlot start.place 10, 16⟩ : Region).contains address 1 → Covers history address)
    (outDesc : ∀ address, (⟨stackSlot start.place 12, 16⟩ : Region).contains address 1 → Covers history address)
    (foot : Snappy.UncompressBlock.RISCV64.Footprint (blockInvocation cursor src size dst len) (publicSchedule (blockPlacement start.place src size dst len))) :
    Owned start.place history (publicSchedule (blockPlacement start.place src size dst len)) := by
  let p := start.place
  let child := blockPlacement p src size dst len
  let exe := Snappy.UncompressBlock.RISCV64.codeRegion child.code
  have leaf := blockEntry entry cursor ready
  have geo := blockGeometry entry ready
  have inputMem : p.encoded ∈ p.borrowed := by simp [p, Placement.borrowed]
  have codeMem : exe ∈ p.executable := by
    simp [exe, child, blockPlacement, p, Snappy.UncompressBlock.RISCV64.codeRegion, Placement.executable]
  have mutableMem : p.outputBytes ∈ p.mutable := by simp [p, Placement.mutable]
  constructor
  · intro row member op present address byte
    have allowed := foot.1 row member op present
    obtain ⟨i, small, atByte⟩ := byte
    cases kind : op.kind with
    | fetch =>
      change Within p.executable address 1
      unfold InFootprint at allowed
      rw [kind] at allowed
      exact ⟨exe, codeMem, atByte.symm ▸ (containedAt leaf.codeValid allowed small).2⟩
    | read =>
      change BorrowedAt p address ∨ p.frame.contains address 1 ∨ p.outputBytes.contains address 1
      unfold InFootprint at allowed
      rw [kind] at allowed
      change child.sourceHeader.contains op.address op.size ∨ child.outputHeader.contains op.address op.size ∨
        child.source.contains op.address op.size ∨ child.output.contains op.address op.size at allowed
      rcases allowed with first | next | source | output
      · exact .inr (.inl (containsSubregion geo.sourceHeader (atByte.symm ▸ (containedAt leaf.sourceHeaderValid first small).2)))
      · exact .inr (.inl (containsSubregion geo.outputHeader (atByte.symm ▸ (containedAt leaf.outputHeaderValid next small).2)))
      · exact .inl (.inl ⟨p.encoded, inputMem, containsSubregion geo.source
          (atByte.symm ▸ (containedAt leaf.sourceValid source small).2)⟩)
      · exact .inr (.inr (containsSubregion geo.output (atByte.symm ▸ (containedAt leaf.outputValid output small).2)))
    | write =>
      change Within p.mutable address 1
      unfold InFootprint at allowed
      rw [kind] at allowed
      exact ⟨p.outputBytes, mutableMem, containsSubregion geo.output
        (atByte.symm ▸ (containedAt leaf.outputValid allowed small).2)⟩
  · have inherited := inheritBorrowing (prefixRows := history) (newBorrowed := BorrowedAt p) (borrowed := BorrowedByte child)
        (trace := publicSchedule child) (localPast := []) (fun address available => by
          rcases available with first | second | third
          · exact .inr (desc address first)
          · exact .inr (outDesc address second)
          · exact .inl (.inl ⟨p.encoded, inputMem, containsSubregion geo.source third⟩))
        foot.2
    simpa only [List.append_nil] using inherited

end Snappy.FrameUncompress.RISCV64
