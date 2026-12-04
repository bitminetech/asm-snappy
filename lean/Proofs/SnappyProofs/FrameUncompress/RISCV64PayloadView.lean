import SnappyProofs.FrameUncompress.RISCV64LoopInvariant
import SnappyProofs.FrameUncompress.RISCV64Scope
import SnappyProofs.FrameUncompress.RISCV64PublishFrame

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.UncompressBlock.RISCV64 (ByteView)
open Snappy.ReadLength.RISCV64 (Region separatedPoint containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containedAt byteOffsetNat)

def payloadRegion (p : Placement) (produced length : Nat) : Region :=
  ⟨p.output + BitVec.ofNat 64 (24 + produced), length⟩

def KeepsPrefix (p : Placement) (older newer : Memory) (length : Nat) : Prop :=
  (∀ address, (⟨p.output, 8⟩ : Region).contains address 1 → newer.cells address = older.cells address) ∧
  ∀ address, (payloadRegion p 0 length).contains address 1 → newer.cells address = older.cells address

theorem prefixSeparateFromWrites {start : Invocation} (entry : Entry start) {size extra : Nat}
    (fits : 24 + size + extra ≤ start.place.outputBytes.size) :
    (payloadRegion start.place 0 size).disjoint (payloadRegion start.place size extra) ∧
    (⟨start.place.output, 8⟩ : Region).disjoint (payloadRegion start.place size extra) := by
  let p := start.place
  have nat (offset : Nat) (bound : offset ≤ p.outputBytes.size) :
      (p.output + BitVec.ofNat 64 offset).toNat = p.output.toNat + offset := by
    have e := entry.outputEnd
    change p.output.toNat + p.outputBytes.size < 2^64 at e
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64),
      Nat.mod_eq_of_lt (by omega : p.output.toNat + offset < 2^64)]
  have room : 24 + size + extra ≤ p.outputBytes.size := fits
  have base := nat 24 (by omega)
  have next := nat (24 + size) (by omega)
  constructor
  · refine .inr (.inr (.inl ?_))
    change (p.output + BitVec.ofNat 64 24).toNat + size ≤ (p.output + BitVec.ofNat 64 (24 + size)).toNat
    rw [base, next]
    omega
  · refine .inr (.inr (.inl ?_))
    change p.output.toNat + 8 ≤ (p.output + BitVec.ofNat 64 (24 + size)).toNat
    rw [next]
    omega

theorem appendPayload {p : Placement} {memory : Memory} {left right : ByteArray}
    (priorBytes : ByteView memory (p.output + 24#64) left)
    (suffix : ByteView memory (p.output + BitVec.ofNat 64 (24 + left.size)) right) :
    ByteView memory (p.output + 24#64) (left ++ right) := by
  intro i bound
  have length : i < left.size + right.size := by rwa [ByteArray.size_append] at bound
  rw [getElem!_pos (left ++ right) i bound]
  by_cases old : i < left.size
  · rw [ByteArray.getElem_append_left old]
    have before := priorBytes i old
    rwa [getElem!_pos left i old] at before
  · have new : i - left.size < right.size := by omega
    have after := suffix (i - left.size) new
    rw [getElem!_pos right (i - left.size) new] at after
    rw [ByteArray.getElem_append_right (by omega)]
    have sum : 24 + left.size + (i - left.size) = 24 + i := by omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, sum] at after
    change memory.read8 (p.output + BitVec.ofNat 64 24 + BitVec.ofNat 64 i) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact after

theorem prefixRead {start : Invocation} (entry : Entry start) {before after : Memory}
    {bytes : ByteArray} (preserved : KeepsPrefix start.place before after bytes.size)
    (fits : 24 + bytes.size ≤ start.place.outputBytes.size) (already : ByteView before (start.place.output + 24#64) bytes) :
    ByteView after (start.place.output + 24#64) bytes := by
  intro index small
  have again : (payloadRegion start.place 0 bytes.size).valid := by
    have room := outputContained entry (offset := 24) (length := bytes.size) fits
    exact Snappy.Uncompress.RISCV64.containedRegionValid room (entryMutable entry (by simp [Placement.mutable]))
  have atByte := containsOffset again (offset := index) (width := 1) (by change index + 1 ≤ bytes.size; omega) (by decide)
  change (payloadRegion start.place 0 bytes.size).contains
    (start.place.output + 24#64 + BitVec.ofNat 64 index) 1 at atByte
  unfold Arm64.Memory.read8
  rw [preserved.2 _ atByte]
  exact already index small

theorem prefixCapacity {start : Invocation} (entry : Entry start) {before after : Memory}
    {length : Nat} (preserved : KeepsPrefix start.place before after length) :
    after.read64 start.place.output = before.read64 start.place.output := by
  apply read64_eq_of_cells
  intro i small
  have out := entry.outputEnd
  have region : (⟨start.place.output, 8⟩ : Region).valid := by
    change start.place.output.toNat + 8 ≤ 2^64
    change start.place.output.toNat + max 8 start.place.capacity < 2^64 at out
    omega
  exact preserved.1 _ (containsOffset region (offset := i) (width := 1) (by change _ ≤ 8; omega) (by decide))

end Snappy.FrameUncompress.RISCV64
