import SnappyProofs.FrameCompress.ARM64EncoderRead
import SnappyProofs.FrameCompress.ARM64Expected
import SnappyProofs.CompressBlock.ARM64PublicTrace
import SnappyProofs.CompressBlock.ARM64LiteralBytes

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (disjointOffsets)
open Snappy.CompressBlock.ARM64
  (InExtent CallResult PublicCallAgree ScratchIsolation publicRead scratchByte
    callSource callCount callOutput callInput spanBytes read64_extract public_outcome)

theorem public_frame {s t : Invocation} (same : publicEq s t) :
    stackFloor s.cpu = stackFloor t.cpu := by
  unfold stackFloor
  rw [same.2.1]

private theorem ChunkEncoderReady.public_region {s : Invocation} {cpu : State} {position width groups : Nat}
    (entry : Entry s) (chunk : ChunkEncoderReady s cpu position width groups) {a : Addr}
    (readable : publicRead cpu a) : regionByte (frameRegion s) a ∨ regionByte s.place.source a := by
  rcases readable with first | second | cursor | src
  · left
    rcases first with ⟨i, fits, place⟩
    refine ⟨96 + i, by change _ < 128; omega, ?_⟩
    rw [place, chunk.span, chunk.current, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  · left
    rcases second with ⟨i, fits, place⟩
    refine ⟨104 + i, by change _ < 128; omega, ?_⟩
    rw [place, chunk.span, chunk.current, BitVec.add_assoc _ 96#64 8#64,
      show 96#64 + 8#64 = 104#64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  · left
    rcases cursor with ⟨i, fits, place⟩
    refine ⟨120 + i, by change _ < 128; omega, ?_⟩
    rw [place, chunk.cursor, chunk.current, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  · right
    rcases src with ⟨i, fits, place⟩
    rw [chunk.count] at fits
    refine ⟨position + i, by have := entry.inputFits; have := chunk.fits; omega, ?_⟩
    rw [place, chunk.source, sourceOffset, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ChunkEncoderReady.isolation {s : Invocation} {cpu : State} {position width groups : Nat}
    (entry : Entry s) (chunk : ChunkEncoderReady s cpu position width groups) :
    ScratchIsolation (blockBase s.place.code) cpu := by
  have excludes {a : Addr} (shared : publicRead cpu a) (written : regionByte s.place.scratch a) : False := by
    obtain ⟨j, hj, addr⟩ := written
    rcases chunk.public_region entry shared with frame | input
    · obtain ⟨i, hi, same⟩ := frame
      exact (disjointOffsets (entry.region_valid (frameRegion s) (by simp))
        (entry.region_valid s.place.scratch (by simp)) (entry.stackSeparate s.place.scratch (by simp))
        hi hj) (same.symm.trans addr)
    · obtain ⟨i, hi, same⟩ := input
      exact (disjointOffsets (entry.region_valid s.place.scratch (by simp))
        (entry.region_valid s.place.source (by simp [borrowed]))
        (entry.scratchSeparate s.place.source (by simp [borrowed])) hj hi) (addr.symm.trans same)
  constructor
  · intro a shared written
    obtain ⟨i, fits, place⟩ := written
    have capacity := chunk.capacity
    have phys := entry.scratchFits
    refine excludes shared ⟨8 + i, by unfold scratchBytes at capacity; omega, ?_⟩
    rw [place, chunk.table, BitVec.add_assoc, ← BitVec.ofNat_add]
  · intro a shared written
    obtain ⟨i, fits, place⟩ := written
    have capacity := chunk.capacity
    have phys := entry.scratchFits
    have budget := scratch_fits chunk.maximum
    have prefixFits := chunk.preLength
    rw [chunk.count] at fits
    change i < SnappyReference.blockBound width at fits
    refine excludes shared ⟨blockOffset + groups + i, by omega, ?_⟩
    rw [place, chunk.initialOut, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ChunkEncoderReady.public_agree {left right : Invocation} (same : publicEq left right)
    {s t : State} {position width : Nat} (leftEntry : Entry left) (rightEntry : Entry right)
    (a : ChunkEncoderReady left s position width (Snappy.FrameCompress.preamble width).length)
    (b : ChunkEncoderReady right t position width (Snappy.FrameCompress.preamble width).length) :
    PublicCallAgree s t := by
  have frame : s.sp = t.sp := a.current.trans ((public_frame same).trans b.current.symm)
  have descriptor : s.readReg64 .x0 = t.readReg64 .x0 := by rw [a.span, b.span, frame]
  have cursor : s.readReg64 .x2 = t.readReg64 .x2 := by rw [a.cursor, b.cursor, frame]
  have source : callSource s = callSource t := by rw [a.source, b.source, same.1]
  have size : callCount s = callCount t := a.count.trans b.count.symm
  have output : callOutput s = callOutput t := by rw [a.initialOut, b.initialOut, same.1]
  have alike : (callInput s).toList = (callInput t).toList := by
    rw [block_input_matches_chunk leftEntry a, block_input_matches_chunk rightEntry b, same.1]
  have input : spanBytes s.mem (callSource s) (callCount s) = spanBytes t.mem (callSource s) (callCount s) := by
    unfold callInput at alike
    rw [source, size]
    simpa [EthLib.Base.toList_eq_data_toList, source, size] using alike
  have word (addr : Addr) (i : Nat) (fits : i < 8) (eq : s.mem.read64 addr = t.mem.read64 addr) :
      s.mem.read8 (addr + BitVec.ofNat 64 i) = t.mem.read8 (addr + BitVec.ofNat 64 i) := by
    rw [← read64_extract _ _ _ fits, ← read64_extract _ _ _ fits, eq]
  refine ⟨⟨descriptor, by rw [a.table, b.table, same.1], cursor, source, size, output, ?_⟩,
    by rw [a.link, b.link, same.1]⟩
  intro addr shared
  rcases shared with ⟨i, within, rfl⟩ | ⟨i, within, rfl⟩ | ⟨i, within, rfl⟩ | ⟨i, within, rfl⟩
  · exact word _ i within (show callSource s = t.mem.read64 (s.readReg64 .x0) by rwa [descriptor])
  · apply word _ i within
    rw [descriptor]
    apply BitVec.eq_of_toNat_eq
    unfold callCount at size
    rwa [descriptor] at size
  · exact word _ i within (show callOutput s = t.mem.read64 (s.readReg64 .x2) by rwa [cursor])
  · have equal := congrArg (fun xs : List UInt8 => xs[i]?) input
    simp only [spanBytes, List.getElem?_ofFn, dite_eq_left within, Option.some.injEq] at equal
    exact congrArg UInt8.toBitVec equal

theorem ChunkEncoderReady.public_result {left right : Invocation} (same : publicEq left right) {s t l r : State}
    {position width na nb : Nat} {leftBytes rightBytes : ByteArray}
    {ta tb : List Snappy.CompressBlock.ARM64.Access}
    (leftEntry : CallEntry left) (rightEntry : CallEntry right)
    (a : ChunkEncoderReady left s position width (Snappy.FrameCompress.preamble width).length)
    (b : ChunkEncoderReady right t position width (Snappy.FrameCompress.preamble width).length)
    (leftResult : CallResult (blockBase left.place.code) s l leftBytes na ta)
    (rightResult : CallResult (blockBase right.place.code) t r rightBytes nb tb) :
    na = nb ∧ ta = tb ∧ leftBytes.toList = rightBytes.toList := by
  have leftSpec := replay_block_grants leftEntry.1 leftEntry.2 a
  have rightSpec := replay_block_grants rightEntry.1 rightEntry.2 b
  have rightRun := rightResult.runs
  have address : right.place.code = left.place.code := congrArg Placement.code same.1.symm
  rw [address] at rightSpec rightRun
  obtain ⟨steps, trace, _, length, limited, lo, hi, bytes⟩ :=
    public_outcome leftSpec rightSpec (a.isolation leftEntry.1)
      (a.public_agree same leftEntry.1 rightEntry.1 b) leftResult.runs rightRun
  have n := a.maximum
  have leftSize := block_result_bound leftEntry.1 a leftResult
  have rightSize := block_result_bound rightEntry.1 b rightResult
  rw [a.count] at limited
  unfold SnappyReference.blockBound at limited leftSize rightSize
  have leftEq := congrArg BitVec.toNat ((BitVec.add_right_inj (callOutput s)).mp (leftResult.cursor.symm.trans lo))
  have rightEq := congrArg BitVec.toNat ((BitVec.add_right_inj (callOutput t)).mp (rightResult.cursor.symm.trans hi))
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : length < 2^64),
    Nat.mod_eq_of_lt (by omega : leftBytes.size < 2^64)] at leftEq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : length < 2^64),
    Nat.mod_eq_of_lt (by omega : rightBytes.size < 2^64)] at rightEq
  refine ⟨steps, trace, ?_⟩
  calc
    leftBytes.toList = spanBytes l.mem (callOutput s) leftBytes.size := leftResult.output.symm
    _ = spanBytes l.mem (callOutput s) length := congrArg _ leftEq
    _ = spanBytes r.mem (callOutput t) length := bytes
    _ = spanBytes r.mem (callOutput t) rightBytes.size := congrArg _ rightEq.symm
    _ = rightBytes.toList := rightResult.output

end Snappy.FrameCompress.ARM64
