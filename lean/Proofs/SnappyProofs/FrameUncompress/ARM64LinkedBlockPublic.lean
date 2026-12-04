import SnappyProofs.FrameUncompress.ARM64BlockPublic
import SnappyProofs.FrameUncompress.ARM64PackedChunk

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access CompletedRun SameControl spanWords publicEncoding sourceBytes
  entryControlLive completedPublicOfControl)

set_option maxRecDepth 25000
set_option maxHeartbeats 7200000

private theorem natWord {w : Addr} {n : Nat} (eq : w.toNat = n) : w = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← eq, Nat.mod_eq_of_lt w.isLt]

private theorem linkedWords {origin : Invocation} {s : State}
    {source length previous produced : Nat}
    (slices : BlockSlices origin s source length previous produced) :
    spanWords (blockState origin.code s) =
      [origin.data + BitVec.ofNat 64 source, BitVec.ofNat 64 length,
        origin.output + BitVec.ofNat 64 (24 + previous), BitVec.ofNat 64 produced] := by
  have shape := blockLayout origin.code s
  obtain ⟨_, srcSize, _, dstSize⟩ := blockWords origin.code s
  rw [spanWords, shape.sourceBase, shape.outputBase, shape.sourceSpan, shape.outputSpan, BitVec.add_assoc,
    BitVec.add_assoc]
  change [elementAddress s, (blockState origin.code s).mem.read64 (s.sp + 104#64), chunkOutput s,
    (blockState origin.code s).mem.read64 (s.sp + 120#64)] = _
  rw [
    srcSize, dstSize, slices.sourcePointer, slices.destination, natWord slices.sourceSize, natWord slices.destinationSize]

theorem linkedBlockPublic {l r : Invocation} {left right lf rf : State}
    {source length previous produced lc rc : Nat} {lt rt : List Access}
    (same : PublicEq l r)
    (ls : BlockSlices l left source length previous produced)
    (rs : BlockSlices r right source length previous produced)
    (le : Entry l) (re : Entry r)
    (leftEntry : Snappy.UncompressBlock.ARM64.CallEntry (blockState l.code left))
    (rightEntry : Snappy.UncompressBlock.ARM64.CallEntry (blockState r.code right))
    (leftRun : CompletedRun (blockState l.code left) lf lc lt)
    (rightRun : CompletedRun (blockState r.code right) rf rc rt)
    (flags : (blockState l.code left).pstate = (blockState r.code right).pstate)
    (encoding : sourceBytes (blockState l.code left) = sourceBytes (blockState r.code right)) :
    lc = rc ∧ lt = rt := by
  have lshape := blockLayout l.code left
  have rshape := blockLayout r.code right
  have sameCode : (blockState l.code left).pc = (blockState r.code right).pc := by
    change blockBase l.code = blockBase r.code
    rw [same.code]
  have stack : left.sp = right.sp := by
    rw [liveFrameBase le ls.frame, liveFrameBase re rs.frame]
    simp only [frameRegion, same.stack]
  have kept : SameControl 0 (blockState l.code left) (blockState r.code right) := by
    refine ⟨sameCode, flags, ?_⟩
    intro reg live
    have used := entryControlLive reg live
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with h | h | h | h <;> subst reg
    · exact lshape.sourceSpan.trans (by rw [stack]; exact rshape.sourceSpan.symm)
    · exact lshape.outputSpan.trans (by rw [stack]; exact rshape.outputSpan.symm)
    · rw [lshape.returnLink, rshape.returnLink, same.code]
    · change (0#64 : Addr) = 0#64
      rfl
  have equalWords : spanWords (blockState l.code left) = spanWords (blockState r.code right) := by
    rw [linkedWords ls, linkedWords rs, same.data, same.output]
  have sameEncoding : publicEncoding (blockState l.code left) = publicEncoding (blockState r.code right) := by
    unfold publicEncoding
    rw [encoding, lshape.sourceSize, rshape.sourceSize, lshape.outputSize, rshape.outputSize,
      ls.sourceSize, rs.sourceSize, ls.destinationSize, rs.destinationSize]
  exact completedPublicOfControl leftEntry rightEntry kept equalWords sameEncoding leftRun rightRun

end Snappy.FrameUncompress.ARM64
