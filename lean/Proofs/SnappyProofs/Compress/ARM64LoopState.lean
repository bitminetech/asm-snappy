import SnappyProofs.Compress.ARM64BlockReturn
import SnappyProofs.Compress.ARM64ChunkGate
import SnappyProofs.Compress.ARM64ChunkSpan

namespace Snappy.Compress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open EthLib.Networking.Encoding.Varint (encodeAux)
open Snappy.GetUncompressedLength.ARM64 (StackSaved StackReadable)
open Snappy.CompressBlock.ARM64 (spanBytes callCount callInput callOutput callSource tightOutput)

def prefixBytes (start : Invocation) : List UInt8 := encodeAux start.place.input.size 5

def bodyBytes (start : Invocation) (encoded : List UInt8) : List UInt8 := prefixBytes start ++ encoded

structure LoopState (start : Invocation) (s : State) (consumed : Nat) (encoded : List UInt8) : Prop where
  pc : s.pc = start.cpu.pc + 156#64
  running : s.status = .Running
  stack : s.sp = (frameRegion start).base
  source : s.readReg64 .x19 = start.place.source.base
  count : (s.readReg64 .x20).toNat = start.place.input.size
  scratch : s.readReg64 .x21 = start.place.scratch.base
  target : s.readReg64 .x22 = start.place.target.base
  position : (s.readReg64 .x23).toNat = consumed
  within : consumed ≤ start.place.input.size
  cursor : s.mem.read64 (blockCursorSlot s) =
    start.place.target.base + BitVec.ofNat 64 (24 + (bodyBytes start encoded).length)
  output : spanBytes s.mem (outputBody start) (bodyBytes start encoded).length = bodyBytes start encoded
  reference : Chunks (inputPrefix start consumed) encoded
  used : (bodyBytes start encoded).length ≤ SnappyReference.blockBound start.place.input.size
  room : consumed < start.place.input.size →
    (bodyBytes start encoded).length ≤ consumed + consumed / 15 + consumed / 65536 + 5
  memory : MemoryKept start s.mem
  saved : StackSaved start.cpu s.mem
  stackRead : StackReadable s.mem (frameRegion start).base

theorem stackAlignedAt {start : Invocation} (entry : Entry start) {s : State}
    (equal : s.sp = (frameRegion start).base) : s.spAligned = true := by
  unfold State.spAligned
  rw [equal]
  exact beq_iff_eq.mpr entry.frame_alignment

theorem frameSlotAway (base : Addr) (left right i j : Nat)
    (leftInside : left + i < 128) (rightInside : right + j < 128)
    (distinct : left + i ≠ right + j) :
    base + BitVec.ofNat 64 left + BitVec.ofNat 64 i ≠
      base + BitVec.ofNat 64 right + BitVec.ofNat 64 j := by
  intro same
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at same
  have natural := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : left + i < 2^64),
    Nat.mod_eq_of_lt (by omega : right + j < 2^64)] at natural
  exact distinct natural

theorem chunkCount_bound {n consumed : Nat} (more : consumed < n) :
    0 < min (n - consumed) 65536 ∧ min (n - consumed) 65536 ≤ 65536 ∧
      consumed + min (n - consumed) 65536 ≤ n := by omega

theorem Entry.chunk_room {start : Invocation} (entry : Entry start) {s : State} {consumed : Nat}
    {encoded : List UInt8} (state : LoopState start s consumed encoded) (more : consumed < start.place.input.size)
    (outputCapacity : SnappyReference.byteListHeaderSize + SnappyReference.blockBound start.place.input.size ≤
      start.place.outputCapacity) :
    24 + (bodyBytes start encoded).length + tightOutput (min (start.place.input.size - consumed) 65536) ≤
      start.place.outputCapacity := by
  have next := next_chunk_room (chunkCount_bound more).2.2 (state.room more)
  unfold SnappyReference.byteListHeaderSize at outputCapacity
  change 24 + (bodyBytes start encoded).length + (3 + min (start.place.input.size - consumed) 65536 +
    min (start.place.input.size - consumed) 65536 / 6) ≤ start.place.outputCapacity
  have accessible := entry.capacityFits
  omega

end Snappy.Compress.ARM64
