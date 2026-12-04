import SnappyProofs.FrameUncompress.X86_64ReaderEntry
import SnappyProofs.Crc32c.X86_64Call

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Region containsOffset distinctAddresses)

namespace Checksum

open Snappy.Crc32c.X86_64 (SeparateOutput Payload CallInput CallResult tableOffset)

set_option maxRecDepth 23000 in
private theorem checksumImageBound :
    ∀ row ∈ Snappy.Crc32c.X86_64.sites, row.offset + row.bytes.length ≤ 68 := by decide +kernel

theorem preservedImage {start : Invocation} (entry : Entry start) {m : Mem} (frame : CellFrame start m) :
    Snappy.Crc32c.X86_64.ImageLoaded (crcBase start.place.code) m := by
  constructor
  · intro row member
    rw [← entry.checksum.code row member]
    unfold Snappy.Crc32c.X86_64.Site.bytesAt
    simp only [List.length_map, List.length_range]
    apply List.map_congr_left
    intro i ranges
    have lane := List.mem_range.mp ranges
    have endAt := checksumImageBound row member
    have code : start.place.crcCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
    have fromCode := containsOffset (entry.codeValid code) (offset := row.offset + i) (width := 1)
      (by change _ ≤ 68; omega) (by decide)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at fromCode
    congr 1
    exact frame _ (outsideWrites entry (List.mem_append_left _ code) fromCode)
  · intro index
    have table : start.place.crcTable ∈ start.place.borrowed := by simp [Placement.borrowed]
    have valid := entry.borrowedValid table
    have region := containsOffset valid (offset := 4 * index.val) (width := 4)
      (by have := index.isLt; change _ ≤ 1024; omega) (by decide)
    have normalized : crcBase start.place.code + BitVec.ofNat 64 (tableOffset + 4 * index.val) =
        start.place.crcTable.base + BitVec.ofNat 64 (4 * index.val) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    rw [normalized, frame.borrowedRead entry table (size := .d) region, ← normalized]
    exact entry.checksum.table index

private theorem geometry {start : Invocation} (entry : Entry start) {region : Region}
    (valid : region.valid) (apart : (localSlot start.place 8 8).disjoint region) :
    SeparateOutput (start.place.frameStart + 8#64) region.base region.size := by
  intro address overlaps destination
  obtain ⟨i, inOther, same⟩ := overlaps
  obtain ⟨j, inLocal, localEq⟩ := destination
  have other := containsOffset valid (offset := i) (width := 1) (by omega) (by decide)
  have contained := localOwned entry (offset := 8) (width := 8) (by decide) (by decide)
  have localValid := Snappy.GetUncompressedLength.X86_64.validSubregion
    (entry.mutableValid (region := start.place.scratch) (by simp [Placement.mutable])) contained
  have write := containsOffset localValid (offset := j) (width := 1)
    (by change j + 1 ≤ 8; omega) (by decide)
  exact distinctAddresses apart (localEq.symm ▸ write) (same.symm ▸ other)

structure Ready (start : Invocation) (s : Cpu) (bytes : ByteArray) : Prop where
  pc : s.rip = crcBase start.place.code
  live : s.ms = none
  frame : CellFrame start s.mem
  stack : s.regs.rsp = start.place.frameStart
  descriptor : s.regs.rdi = start.place.frameStart + 24#64
  output : s.regs.rsi = start.place.frameStart + 8#64
  continuation : s.mem.readSize .q start.place.frameStart = start.place.code + 422#64
  length : bytes.size = (Snappy.Crc32c.X86_64.lengthWord s).toNat
  noWrap : (Snappy.Crc32c.X86_64.startWord s).toNat + bytes.size < 2 ^ 64
  payload : Payload s.mem (Snappy.Crc32c.X86_64.startWord s) bytes.data.toList

set_option maxRecDepth 25000 in
theorem typedEntry {start : Invocation} (entry : Entry start) {s : Cpu} {bytes : ByteArray}
    (ready : Ready start s bytes) : CallInput s bytes := by
  have wrapper : start.place.wrapperCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
  have checksum : start.place.crcCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
  have table : start.place.crcTable ∈ start.place.borrowed := by simp [Placement.borrowed]
  have writable : start.place.scratch ∈ start.place.mutable := by simp [Placement.mutable]
  have output := localOwned entry (offset := 8) (width := 8) (by decide) (by decide)
  have codeValid := entry.codeValid checksum
  have tableValid := entry.borrowedValid table
  have disjointCode := entry.disjointWrites _ writable _ (List.mem_append_left _ checksum)
  have disjointTable := entry.disjointWrites _ writable _ (List.mem_append_right _ table)
  refine ⟨ready.pc.symm ▸ preservedImage entry ready.frame, ready.live, ?_, ?_, ?_, ready.length, ready.noWrap,
    ready.payload, ?_, ?_, ?_⟩
  · rw [ready.pc]
    exact codeValid.2 22 (by change 22 < 68; decide)
  · rw [ready.pc]
    exact codeValid.2 52 (by change 52 < 68; decide)
  · unfold Snappy.Crc32c.X86_64.returnAddress
    rw [ready.stack, ready.continuation]
    exact (entry.codeValid wrapper).2 422 (by change 422 < 567; decide)
  · rw [ready.output, ready.pc]
    exact geometry entry codeValid (Snappy.GetUncompressedLength.X86_64.disjointSubregions output disjointCode)
  · rw [ready.output, ready.pc]
    exact geometry entry tableValid (Snappy.GetUncompressedLength.X86_64.disjointSubregions output disjointTable)
  · rw [ready.output, ready.stack]
    have grab := localOwned entry (offset := 0) (width := 8) (by decide) (by decide)
    have v := Snappy.GetUncompressedLength.X86_64.validSubregion (entry.mutableValid writable) grab
    have apart := localSeparate entry (left := 8) (right := 0) (m := 8) (n := 8) (by decide) (by decide) (by decide)
    have noOverlap := geometry entry v apart
    simpa only [localSlot, BitVec.add_zero] using noOverlap

theorem runChecksum {start : Invocation} (entry : Entry start) {s : Cpu} {bytes : ByteArray}
    (ready : Ready start s bytes) :
    ∃ final trace, CallResult s final bytes trace ∧
      Path start.place.code (trace.map checksumAccesses) s final ∧
      final.rip = start.place.code + 422#64 ∧ CellFrame start final.mem := by
  obtain ⟨final, trace, ran⟩ := Snappy.Crc32c.X86_64.call (typedEntry entry ready)
  have linked := ran.path
  rw [ready.pc] at linked
  have effect := ran.mem
  rw [ready.output] at effect
  refine ⟨final, trace, ran, (linkChecksum entry ran.live linked).2, ?_, ?_⟩
  · rw [ran.pc]
    unfold Snappy.Crc32c.X86_64.returnAddress
    rw [ready.stack, ready.continuation]
  · rw [effect]
    have writable : start.place.scratch ∈ start.place.mutable := by simp [Placement.mutable]
    exact ready.frame.store entry writable (size := .q) (localOwned entry (offset := 8) (by decide) (by decide)) _

end Checksum
end Snappy.FrameUncompress.X86_64
