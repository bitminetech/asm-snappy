import SnappyProofs.FrameUncompress.ARM64Ownership
import SnappyProofs.FrameUncompress.ARM64BlockSlices

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.UncompressBlock.ARM64 (Access GrantedAfter OwnedTrace OutputByte InputByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

private theorem blockSourceOwned {origin : Invocation} {s : State} {p n previous produced : Nat}
    (entry : Entry origin) (parts : BlockSlices origin s p n previous produced)
    {address : Addr} (owned : Snappy.UncompressBlock.ARM64.SourceByte (blockState origin.code s) address) :
    BorrowedByte origin address := by
  let layout := blockLayout origin.code s
  obtain ⟨i, within, eq⟩ := owned
  have extent : i < n := by
    change i < Snappy.UncompressBlock.ARM64.sourceSize (blockState origin.code s) at within
    rwa [layout.sourceSize, parts.sourceSize] at within
  change address = Snappy.UncompressBlock.ARM64.sourceBase (blockState origin.code s) + BitVec.ofNat 64 i at eq
  rw [layout.sourceBase, parts.sourcePointer, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have fits := parts.sourceRoom
  refine ⟨dataRegion origin, by simp [borrowedRegions], ?_⟩
  rw [eq]
  exact containsOffset (entry.valid _ (by simp [borrowedRegions])) (i := p + i) (width := 1)
    (by change p + i + 1 ≤ origin.bytes.size; omega) (by decide)

private theorem blockTargetOwned {origin : Invocation} {s : State} {p n previous produced : Nat}
    (entry : Entry origin) (parts : BlockSlices origin s p n previous produced)
    {address : Addr} (owned : OutputByte (blockState origin.code s) address) :
    (outputRegion origin).contains ⟨address, 1⟩ := by
  let layout := blockLayout origin.code s
  obtain ⟨i, within, eq⟩ := owned
  have extent : i < produced := by
    change i < Snappy.UncompressBlock.ARM64.outputSize (blockState origin.code s) at within
    rwa [layout.outputSize, parts.destinationSize] at within
  change address = Snappy.UncompressBlock.ARM64.outputBase (blockState origin.code s) + BitVec.ofNat 64 i at eq
  rw [layout.outputBase, parts.destination, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have room := parts.destinationRoom
  rw [eq]
  exact containsOffset (entry.valid _ (by simp [mutableRegions])) (i := 24 + previous + i) (width := 1)
    (by omega) (by decide)

private theorem blockDescriptorsOwned {origin : Invocation} {s : State} (entry : Entry origin)
    (frame : FrameReady origin s) {offset : Nat} (fits : offset + 16 ≤ 144)
    {a : Addr} (inside : Snappy.UncompressBlock.ARM64.Region (s.sp + BitVec.ofNat 64 offset) 16 a) :
    StackByte origin a := by
  obtain ⟨i, within, pointer⟩ := inside
  rw [pointer, liveFrameBase entry frame, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact frameWindow entry (offset := offset + i) (by omega) (by decide)

private theorem blockGrant {origin : Invocation} {s : State} {p n previous produced : Nat}
    (entry : Entry origin) (parts : BlockSlices origin s p n previous produced)
    {past : List Access} {event : Access} (allow : GrantedAfter (blockState origin.code s) past event) :
    OwnsEvent origin past event := by
  intro address belongs
  have grant := allow address belongs
  cases kind : event.kind <;> rw [kind] at grant
  case fetch =>
    obtain ⟨offset, fits, equal⟩ := grant
    change offset < 380 at fits
    change address = blockBase origin.code + BitVec.ofNat 64 offset at equal
    refine ⟨blockRegion origin, by simp [codeRegions], ?_⟩
    rw [equal]
    exact containsOffset (entry.valid _ (by simp [codeRegions])) (i := offset) (width := 1)
      (by change offset + 1 ≤ 380; omega) (by decide)
  case write => exact ⟨outputRegion origin, by simp [mutableRegions], blockTargetOwned entry parts grant⟩
  case read =>
    rcases grant with owned | ⟨output, prior⟩
    · let layout := blockLayout origin.code s
      rcases owned with sourceHeader | outputHeader | source
      · have h := sourceHeader
        change Snappy.UncompressBlock.ARM64.Region
          (Snappy.UncompressBlock.ARM64.sourceSpan (blockState origin.code s)) 16 address at h
        rw [layout.sourceSpan] at h
        exact .inr (.inl (blockDescriptorsOwned entry parts.frame (offset := 96) (by decide) h))
      · have h := outputHeader
        change Snappy.UncompressBlock.ARM64.Region
          (Snappy.UncompressBlock.ARM64.outputSpan (blockState origin.code s)) 16 address at h
        rw [layout.outputSpan] at h
        exact .inr (.inl (blockDescriptorsOwned entry parts.frame (offset := 112) (by decide) h))
      · exact .inl (blockSourceOwned entry parts source)
    · exact .inr (.inr (.inr ⟨blockTargetOwned entry parts output, storesAtEarlier.mp prior⟩))

theorem blockPathOwned {origin : Invocation} {s : State} {p n previous produced : Nat}
    (entry : Entry origin) (parts : BlockSlices origin s p n previous produced)
    {earlier trace : List Access} (owned : OwnedTrace (blockState origin.code s) earlier trace) :
    Owned origin earlier trace := by
  induction owned with
  | done past => exact .stop past
  | next grant rest ih => exact .step (blockGrant entry parts grant) ih

end Snappy.FrameUncompress.ARM64
