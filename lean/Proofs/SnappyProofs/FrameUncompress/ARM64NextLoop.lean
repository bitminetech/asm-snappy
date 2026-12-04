import SnappyProofs.FrameUncompress.ARM64LoopInvariant
import SnappyProofs.FrameUncompress.ARM64ChunkAdvance
import SnappyProofs.FrameUncompress.ARM64ScalarRows

namespace Snappy.FrameUncompress.ARM64

open Arm64 Snappy.UncompressBlock.ARM64

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

theorem advanceLoop {origin : Invocation} {s : State} {consumed size : Nat} {decoded : ByteArray}
    (entry : Entry origin) (ready : LoopReady origin (s.setPC (origin.code + 88#64)) consumed decoded)
    (atAdvance : s.pc = origin.code + 452#64) (length : (s.readReg64 .x28).toNat = size)
    (fits : consumed + 4 + size ≤ origin.bytes.size) :
    ∃ trace, ActualPath origin 4 trace s (advanced origin.code s) ∧
      LoopReady origin (advanced origin.code s) (consumed + 4 + size) decoded ∧
      (∀ earlier, Owned origin earlier trace) ∧ trace = sequentialFetch origin.code [113, 114, 115, 116] := by
  have path := proceedChunk (s := s) ready.frame.image ready.frame.running atAdvance
  have native (row : Row) (inside : row ∈ advanceRows s) : (Snappy.FrameUncompress.ARM64.decoded row.1).any noData = true := by
    simp only [advanceRows, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl
    · change (Snappy.FrameUncompress.ARM64.decoded ⟨113, by decide⟩).any noData = true
      decide +kernel
    · change (Snappy.FrameUncompress.ARM64.decoded ⟨114, by decide⟩).any noData = true
      decide +kernel
    · change (Snappy.FrameUncompress.ARM64.decoded ⟨115, by decide⟩).any noData = true
      decide +kernel
    · change (Snappy.FrameUncompress.ARM64.decoded ⟨116, by decide⟩).any noData = true
      decide +kernel
  have used : (s.readReg64 .x24).toNat = consumed := ready.index
  have source : origin.bytes.size < 2 ^ 64 := by
    have h := entry.dataEnd
    change origin.data.toNat + origin.bytes.size < 2 ^ 64 at h
    omega
  have within : (s.readReg64 .x24).toNat + 4 + (s.readReg64 .x28).toNat < 2 ^ 64 := by
    rw [used, length]
    omega
  obtain ⟨index, started, mem⟩ := advancedProgress (base := origin.code) within
  rw [used, length] at index
  have first : (advanced origin.code s).readReg64 .x26 = if consumed + 4 + size = 0 then 1#64 else 0#64 := by
    have nonzero : consumed + 4 + size ≠ 0 := by omega
    rw [ite_eq_right nonzero]
    exact started
  have keep (i : BitVec 5) (cursorNot : i ≠ 24#5) (firstNot : i ≠ 26#5) :
      (advanced origin.code s).regs.regs i = s.regs.regs i := by
    simp [advanced, moreChunks, addChunkHeader, addChunkBody, State.setPC, State.advancePC,
      State.writeReg64, RegFile.write, cursorNot, firstNot]
  have f : FrameReady origin (advanced origin.code s) :=
    ⟨ready.frame.image, ready.frame.running, ready.frame.saved, ready.frame.frame, ready.frame.aligned,
      ready.frame.readable, ready.frame.vectors⟩
  have input : (advanced origin.code s).readReg64 .x19 = origin.data :=
    (keep 19 (by decide) (by decide)).trans ready.input
  have total : ((advanced origin.code s).readReg64 .x20).toNat = origin.bytes.size :=
    (congrArg (fun a : Addr => a.toNat) (keep 20 (by decide) (by decide))).trans ready.sourceSize
  have wanted : ((advanced origin.code s).readReg64 .x21).toNat = origin.length :=
    (congrArg (fun a : Addr => a.toNat) (keep 21 (by decide) (by decide))).trans ready.wanted
  have output : (advanced origin.code s).readReg64 .x22 = origin.output :=
    (keep 22 (by decide) (by decide)).trans ready.output
  have report : (advanced origin.code s).readReg64 .x23 = origin.consumed :=
    (keep 23 (by decide) (by decide)).trans ready.report
  have produced : ((advanced origin.code s).readReg64 .x25).toNat = decoded.size :=
    (congrArg (fun a : Addr => a.toNat) (keep 25 (by decide) (by decide))).trans ready.produced
  have payload : (advanced origin.code s).readReg64 .x27 = origin.output + 24#64 :=
    (keep 27 (by decide) (by decide)).trans ready.outputData
  exact ⟨_, wrapperNativePath entry path,
    ⟨rfl, f, ready.memory, input, total, wanted, output, report, index, produced, first, payload, fits,
      ready.outputRange, ready.enough, ready.view, ready.capacity⟩,
    nativeGrantsOwned entry path (NativeGrants.onlyFetch native), checkedSitesTrace path native⟩

end Snappy.FrameUncompress.ARM64
