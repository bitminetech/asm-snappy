import SnappyProofs.FrameUncompress.RISCV64CrcOwnership
import SnappyProofs.FrameUncompress.RISCV64VerifyPayload
import SnappyProofs.UncompressBlock.RISCV64OwnershipTransfer

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Access site)
open Snappy.UncompressBlock.RISCV64 (Covers PrefixCovered)
open Snappy.Crc32c.RISCV64 (maskedOutput)

theorem crcStoreCovered (p : Placement) (offset : Nat) (bytes : ByteArray) :
    StackWritten p (crcSchedule p offset bytes) 10 := by
  intro i small
  have row : ∃ event ∈ crcSchedule p offset bytes, (⟨.write, stackSlot p 10, 8⟩ : Access) ∈ event := by
    unfold crcSchedule
    let record := Snappy.Crc32c.RISCV64.siteEvent (crcBase p.code)
      (Snappy.Crc32c.RISCV64.slot ⟨29, by decide⟩) [] [(stackSlot p 10, 8)]
    refine ⟨checksumObserved record, List.mem_map.mpr ⟨record, ?_, rfl⟩, ?_⟩
    · apply List.mem_append_right
      apply List.mem_append_right
      simp [record, Snappy.Crc32c.RISCV64.suffixEvents]
    · exact List.mem_append_right _ (by simp [record, Snappy.Crc32c.RISCV64.siteEvent])
  obtain ⟨observed, reached, write⟩ := row
  exact coverStore reached write small

theorem compareOwned {start : Invocation} (entry : Entry start) (prior : List Event)
    (result : Bool) (crc : StackWritten start.place prior 10) (stored : StackWritten start.place prior 14)
    (size : StackWritten start.place prior 13) : Owned start.place prior (crcCompareTrace start.place result) := by
  unfold crcCompareTrace
  refine Owned.cons (stackReadOwned entry _ (by decide) 10 crc) ?_
  refine Owned.cons (stackReadOwned entry _ (by decide) 14 stored.extend) ?_
  refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
  split
  · refine Owned.cons (stackReadOwned entry _ (by decide) 13 size.extend.extend.extend) ?_
    exact Owned.cons (wrapperFetch entry _ (by decide)) (wrapperFetch entry _ (by decide))
  · exact ⟨fun _ empty => False.elim (List.not_mem_nil empty), trivial⟩

theorem verifyOwned {start : Invocation} (entry : Entry start) (before : Cursor start)
    {used : Nat} {old chunk : ByteArray} {digest : Addr} (ready : AtChecksum start before used old chunk digest)
    (prior : List Event) (descriptor : StackWritten start.place prior 12) (size : StackWritten start.place prior 13)
    (expected : StackWritten start.place prior 14)
    (written : PrefixCovered (start.place.output + BitVec.ofNat 64 (24 + old.size)) prior chunk.size) :
    Owned start.place prior (verifyPayloadTrace start.place old.size chunk digest) := by
  let p := start.place
  have sp : before.cpu.reg 2 = p.stack := ready.registers.stack
  have capacity := ready.enough
  have total := ready.newSize
  have bounds : 24 + old.size + chunk.size ≤ p.outputBytes.size := by change _ ≤ max 8 start.place.capacity; omega
  have count : (before.memory.read64 (stackSlot p 13)).toNat = chunk.size := by
    have h := entry.outputEnd
    have finite : chunk.size < 2^64 := by change 24 + old.size + chunk.size ≤ start.place.outputBytes.size at bounds; omega
    rw [ready.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt finite]
  obtain ⟨called, _, setup⟩ := crcSetupReplay entry before ready.pc sp
  have given := crcReady setup sp ready.pointer count bounds ready.bytes
  have initialized := stackWordPairCovered entry (trace := prior ++ crcSetupTrace p) 12 (by decide)
    descriptor.extend size.extend
  have root : Owned p prior (crcSetupTrace p) :=
    Owned.cons (wrapperFetch entry _ (by decide)) (Owned.cons (wrapperFetch entry _ (by decide)) (wrapperFetch entry _ (by decide)))
  have middle := crcTraceOwned entry called given (prior ++ crcSetupTrace p) initialized
    (fun i fit => (written i fit).extend)
  have storedCrc := (crcStoreCovered p (24 + old.size) chunk).prepend (front := prior ++ crcSetupTrace p)
  have compare := compareOwned entry ((prior ++ crcSetupTrace p) ++ crcSchedule p (24 + old.size) chunk)
    (decide (maskedOutput chunk = digest)) storedCrc expected.extend.extend size.extend.extend
  exact (root.append middle).append (by simpa only [List.append_assoc] using compare)

end Snappy.FrameUncompress.RISCV64
