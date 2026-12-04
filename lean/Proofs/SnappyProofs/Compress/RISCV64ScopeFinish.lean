import SnappyProofs.Compress.RISCV64ScopeLoop
import SnappyProofs.Compress.RISCV64Functional

noncomputable section

namespace Snappy.Compress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region containsOffset)
open Snappy.UncompressBlock.RISCV64 (Covers)

theorem scopedPublish {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (past : List Event) (allowed : ProducesOutput start.place) (known : CursorWritten start.place past) :
    Scoped raw start past (publishTrace start.place) := by
  have stack : Readable start.place (start.place.stackAt 80) 8 :=
    .inr (.inl (stackWithin entry (by decide : 80 + 8 ≤ 112) (by decide)))
  have outputSize : 24 ≤ start.place.outputCapacity := by
    have cap := allowed.2.2
    unfold requiredCapacity at cap
    omega
  have geom := (metadataGeometry entry outputSize).1
  have storeOffset : Writable start.place (start.place.output.base + 8#64) 8 :=
    .inr (.inl ⟨allowed, ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : 8 ≤ 16) _⟩⟩)
  have storeCount : Writable start.place (start.place.output.base + 16#64) 8 := by
    refine .inr (.inl ⟨allowed, ?_⟩)
    have address : start.place.output.base + 16#64 = (metadataRegion start.place).base + BitVec.ofNat 64 8 := by
      unfold metadataRegion
      change start.place.output.base + 16#64 = start.place.output.base + 8#64 + 8#64
      rw [BitVec.add_assoc]
      rfl
    rw [address]
    exact containsOffset geom (by decide : 8 + 8 ≤ 16) (by decide)
  refine (scopedRead entry past 168 2 8 (start.place.stackAt 80) (by decide) stack
    (fun i h => .inr (known i h))).append ?_
  refine (scopedPure entry _ 170 4 (by decide)).append ((scopedPure entry _ 174 2 (by decide)).append ?_)
  refine (scopedPure entry _ 176 2 (by decide)).append ?_
  refine (scopedWrite entry _ 178 4 8 (start.place.output.base + 8#64) (by decide) storeOffset).append ?_
  refine (scopedWrite entry _ 182 4 8 (start.place.output.base + 16#64) (by decide) storeCount).append ?_
  exact (scopedPure entry _ 186 2 (by decide)).append (scopedPure entry _ 188 2 (by decide))

theorem startFrameWritten (p : Placement) : FrameWritten p (startTrace p) := by
  have saved := headerFrameWritten p
  unfold startTrace
  exact (saved.extend _).extend _

theorem scopedSuccess {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (allowed : ProducesOutput start.place) {after : Cursor start} {bytes : List UInt8} {trace : List Event}
    (actual : SuccessExecution start raw after bytes trace) :
    Scoped raw start [] trace := by
  obtain ⟨head, finish, loopTrace, ran, rfl⟩ := actual.callLoop
  have init := (scopedStart entry []).append (scopedPrefix entry _ allowed)
  have saved : FrameWritten start.place (([] ++ startTrace start.place) ++ prefixSchedule start.place) :=
    (startFrameWritten start.place).extend _
  have cursor : CursorWritten start.place (([] ++ startTrace start.place) ++ prefixSchedule start.place) :=
    prefixCursorWritten start.place _
  have loop := scopedLoop entry ran _ cursor
  have unwind := (scopedPublish entry _ allowed (cursor.extend loopTrace)).append
    (scopedRestore entry _ ((saved.extend loopTrace).extend _))
  exact (init.append loop).append unwind

end Snappy.Compress.RISCV64
