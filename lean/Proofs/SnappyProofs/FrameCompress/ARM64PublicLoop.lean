import SnappyProofs.FrameCompress.ARM64Loop

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)

theorem public_nextWidth {s t : Invocation} (same : publicEq s t) (position : Nat) :
    nextWidth s position = nextWidth t position := by
  unfold nextWidth
  rw [same.1]

theorem IterationObservation.public {s t : Invocation} (same : publicEq s t)
    (left : CallEntry s) (right : CallEntry t) {position dst : Nat} {a b : List UInt8} {xs ys : List Access}
    (one : IterationObservation s position dst a xs) (two : IterationObservation t position dst b ys) :
    a = b ∧ xs = ys := by
  obtain ⟨sa, sf, x, na, ta, ga, ra, outA, traceA⟩ := one
  obtain ⟨sb, sg, y, nb, tb, gb, rb, outB, traceB⟩ := two
  rw [← public_nextWidth same position] at gb outB
  obtain ⟨_, trace, bytes⟩ := ga.public_result same left right gb ra rb
  have blocks : a = b := by rw [outA, outB, bytes]
  refine ⟨blocks, ?_⟩
  rw [traceA, traceB, blocks, trace]
  unfold Schedule.iteration Schedule.checksum Schedule.emit
  rw [public_nextWidth same position, public_frame same, same.1]

theorem LoopObservation.public {s t : Invocation} (same : publicEq s t)
    (left : CallEntry s) (right : CallEntry t) {position dst : Nat} {a b : List UInt8} {xs ys : List Access}
    (one : LoopObservation s position dst a xs) (two : LoopObservation t position dst b ys) :
    a = b ∧ xs = ys := by
  induction one generalizing b ys with
  | done pos out position =>
    cases two with
    | done _ _ _ => exact ⟨rfl, by rw [same.1]⟩
    | next more _ _ => rw [← same.1] at more; omega
  | next more first future ih =>
    cases two with
    | done _ _ pos =>
      rw [← same.1] at pos
      omega
    | next _ second finish =>
      obtain ⟨sameBlock, sameTrace⟩ := first.public same left right second
      rw [← sameBlock, ← public_nextWidth same, ← same.1] at finish
      obtain ⟨rest, suffix⟩ := ih finish
      exact ⟨by rw [rest, sameBlock, public_nextWidth same, same.1], by rw [sameTrace, suffix]⟩

end Snappy.FrameCompress.ARM64
