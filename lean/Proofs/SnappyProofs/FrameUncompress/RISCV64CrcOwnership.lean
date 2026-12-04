import SnappyProofs.FrameUncompress.RISCV64CrcSchedule
import SnappyProofs.FrameUncompress.RISCV64LocalGrants

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Access Event Region containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion)
open Snappy.UncompressBlock.RISCV64 (Covers)
open Snappy.Crc32c.RISCV64 (CallInput payloadStart payloadCount tableStart schedule observed_owned)

private theorem crcFetchLane {start : Invocation} (entry : Entry start) {address : Addr}
    (inImage : Snappy.Crc32c.RISCV64.ImageByte (crcBase start.place.code) address) :
    Within start.place.executable address 1 := by
  let exe : Region := ⟨crcBase start.place.code, 100⟩
  have member : exe ∈ start.place.executable := by simp [exe, Placement.executable]
  obtain ⟨i, extent, atByte⟩ := inImage
  have owns := containsOffset (entryExecutable entry member) (offset := i) (width := 1) (by change _ ≤ 100; omega) (by decide)
  exact ⟨exe, member, atByte.symm ▸ owns⟩

set_option maxRecDepth 24000 in
theorem crcTraceOwned {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {offset : Nat} {bytes : ByteArray} (ready : CrcReady start cursor offset bytes) (history : List Event)
    (desc : ∀ address, (⟨stackSlot start.place 12, 16⟩ : Region).contains address 1 → Covers history address)
    (payload : ∀ i < bytes.size, Covers history (start.place.output + BitVec.ofNat 64 offset + BitVec.ofNat 64 i)) :
    Owned start.place history (crcSchedule start.place offset bytes) := by
  let p := start.place
  have input : CallInput cursor.machine cursor.memory cursor.cpu bytes :=
    crcCallInput entry cursor ready (crcCode entry cursor)
  have rights (original : Snappy.Crc32c.RISCV64.Event) (present : original ∈ schedule cursor.memory cursor.cpu bytes) :=
    observed_owned input present
  have source : payloadStart cursor.memory cursor.cpu = p.output + BitVec.ofNat 64 offset := by
    rw [payloadStart, ready.descriptor, ready.pointer]
  have count : (payloadCount cursor.memory cursor.cpu).toNat = bytes.size := input.extent.symm
  have table : tableStart cursor.cpu = p.table.base := by rw [tableStart, ready.pc]; rfl
  have descriptorValid : (⟨stackSlot p 12, 16⟩ : Region).valid :=
    Snappy.Uncompress.RISCV64.containedRegionValid (stackContained entry (offset := 96) (length := 16) (by decide))
      (entryMutable entry (by simp [Placement.mutable]))
  have tableMem : p.table ∈ p.borrowed := by simp [p, Placement.borrowed]
  have tableValid := entry.mapped _ (List.mem_append_left _ (List.mem_append_right _ tableMem))
  have readLane (address : Addr) (readable : Snappy.Crc32c.RISCV64.ReadOwned cursor.memory cursor.cpu address) :
      (BorrowedAt p address ∨ p.frame.contains address 1 ∨ p.outputBytes.contains address 1) ∧
      (BorrowedAt p address ∨ Covers history address) := by
    rcases readable with ⟨j, fit, atByte⟩ | ⟨j, fit, atByte⟩ | ⟨j, fit, atByte⟩
    · change j < 16 at fit
      rw [ready.descriptor] at atByte
      have lane := atByte.symm ▸ containsOffset descriptorValid (offset := j) (width := 1) (by change _ ≤ 16; omega) (by decide)
      exact ⟨.inr (.inl (containsSubregion (stackContained entry (offset := 96) (length := 16) (by decide)) lane)),
        .inr (desc _ lane)⟩
    · rw [count] at fit
      rw [source] at atByte
      have enough := ready.range
      have lane := outputContained entry (offset := offset + j) (length := 1) (by omega)
      have addressExact : address = p.output + BitVec.ofNat 64 (offset + j) := by
        rw [atByte, BitVec.add_assoc, BitVec.ofNat_add]
      exact ⟨.inr (.inr (addressExact.symm ▸ lane)), .inr (atByte.symm ▸ payload j fit)⟩
    · rw [table] at atByte
      have lane := containsOffset tableValid (offset := j) (width := 1) (by change _ ≤ 1024; omega) (by decide)
      have grant : BorrowedAt p address := .inl ⟨p.table, tableMem, atByte.symm ▸ lane⟩
      exact ⟨.inl grant, .inl grant⟩
  rw [← crcScheduleExact ready]
  apply readAfterEarlier
  · intro event member op visible address byte
    obtain ⟨original, present, eq⟩ := List.mem_map.mp member
    rw [← eq, checksumObserved] at visible
    obtain ⟨i, small, loc⟩ := byte
    simp only [List.mem_append] at visible
    rcases visible with (fetch | reads) | writes
    · obtain ⟨a, h, rfl⟩ := List.mem_map.mp fetch
      have source := (rights original present).fetch a h i small
      rw [ready.pc] at source
      exact crcFetchLane entry (loc.symm ▸ source)
    · obtain ⟨a, h, rfl⟩ := List.mem_map.mp reads
      exact (readLane _ (loc.symm ▸ (rights original present).reads a h i small)).1
    · obtain ⟨a, h, rfl⟩ := List.mem_map.mp writes
      obtain ⟨j, fits, out⟩ := (rights original present).writes a h i small
      rw [ready.output] at out
      exact ⟨p.frame, by simp [p, Placement.mutable], (loc.trans out).symm ▸ frameReadLane entry 10 fits⟩
  · intro event member op visible read i small
    obtain ⟨original, present, eq⟩ := List.mem_map.mp member
    rw [← eq, checksumObserved] at visible
    simp only [List.mem_append] at visible
    rcases visible with (fetch | reads) | writes
    · obtain ⟨a, h, rfl⟩ := List.mem_map.mp fetch
      contradiction
    · obtain ⟨a, h, rfl⟩ := List.mem_map.mp reads
      exact (readLane _ ((rights original present).reads a h i small)).2
    · obtain ⟨a, h, rfl⟩ := List.mem_map.mp writes
      contradiction

end Snappy.FrameUncompress.RISCV64
