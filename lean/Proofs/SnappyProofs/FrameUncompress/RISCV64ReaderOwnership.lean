import SnappyProofs.FrameUncompress.RISCV64LocalGrants
import SnappyProofs.FrameUncompress.RISCV64ReaderRun

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region accessesWithin permitted invocationTrace)
open Snappy.GetUncompressedLength.RISCV64 (containedAt containsSubregion)
open Snappy.UncompressBlock.RISCV64 (Covers)

theorem readerTraceOwned {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {offset count : Nat} (ready : ReaderReady start cursor offset count) (history : List Event)
    (desc : ∀ address, (⟨stackSlot start.place 10, 16⟩ : Region).contains address 1 → Covers history address)
    (range : accessesWithin (readerPlacement start.place offset count)
      (invocationTrace (readerInvocation cursor offset count))) :
    Owned start.place history (invocationTrace (readerInvocation cursor offset count)) := by
  let p := start.place
  let child := readerPlacement p offset count
  have leaf := readerLeafEntry entry cursor ready
  have encoded := payloadContained entry ready.range
  have inputMem : p.encoded ∈ p.borrowed := by simp [p, Placement.borrowed]
  have codeMem : child.executable ∈ p.executable := by
    simp [child, p, readerPlacement, Snappy.ReadLength.RISCV64.Placement.executable, Placement.executable]
  have stackMem : p.frame ∈ p.mutable := by simp [p, Placement.mutable]
  have slotSource : p.frame.contains child.descriptor.base child.descriptor.size :=
    stackContained entry (offset := 80) (length := 16) (by decide)
  have slotDestination : p.frame.contains child.output.base child.output.size :=
    stackContained entry (offset := 96) (length := 16) (by decide)
  apply readAfterEarlier
  · intro row member op present address byte
    have allowed := range row member op present
    obtain ⟨i, small, atByte⟩ := byte
    cases kind : op.kind with
    | fetch =>
      change Within p.executable address 1
      unfold permitted at allowed
      rw [kind] at allowed
      exact ⟨child.executable, codeMem, atByte.symm ▸ (containedAt leaf.codeValid allowed small).2⟩
    | read =>
      change BorrowedAt p address ∨ p.frame.contains address 1 ∨ p.outputBytes.contains address 1
      unfold permitted at allowed
      rw [kind] at allowed
      rcases allowed with inDescriptor | inSource
      · exact .inr (.inl (containsSubregion slotSource (atByte.symm ▸ (containedAt leaf.descriptorValid inDescriptor small).2)))
      · exact .inl (.inl ⟨p.encoded, inputMem, containsSubregion encoded
          (atByte.symm ▸ (containedAt leaf.inputValid inSource small).2)⟩)
    | write =>
      change Within p.mutable address 1
      unfold permitted at allowed
      rw [kind] at allowed
      exact ⟨p.frame, stackMem, containsSubregion slotDestination
        (atByte.symm ▸ (containedAt leaf.outputValid allowed small).2)⟩
  · intro row member op present read i small
    have allowed := range row member op present
    unfold permitted at allowed
    rw [read] at allowed
    rcases allowed with inDescriptor | inSource
    · exact .inr (desc _ (containedAt leaf.descriptorValid inDescriptor small).2)
    · exact .inl (.inl ⟨p.encoded, inputMem, containsSubregion encoded (containedAt leaf.inputValid inSource small).2⟩)

end Snappy.FrameUncompress.RISCV64
