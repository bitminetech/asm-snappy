import SnappyProofs.UncompressBlock.RISCV64OwnershipTransfer
import SnappyProofs.UncompressBlock.RISCV64PublicSchedule
import SnappyProofs.GetUncompressedLength.RISCV64Cursor

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containedAt)

theorem source_byte {call : Invocation} (entry : Entry call) {index : Nat} (inside : index < call.place.source.size) :
    BorrowedByte call.place (addressAt call.place.source.base index) :=
  .inr (.inr (containsOffset entry.sourceValid (by omega) (by decide)))

theorem acquired_source {call : Invocation} (entry : Entry call) (past : List Event) (site index : Nat)
    (inside : index < call.place.source.size) :
    Acquired (BorrowedByte call.place) past
      (scheduled call.place.code site [⟨.read, addressAt call.place.source.base index, 1⟩]) :=
  acquire_byte _ _ _ _ _ (.inl (source_byte entry inside))

private theorem descriptor_acquired {call : Invocation} (entry : Entry call) (kind : SpanKind)
    (past : List Event) (delta : Nat) (room : delta + 8 ≤ 16) :
    Acquired (BorrowedByte call.place) past
      (scheduled call.place.code (kind.start + delta / 4)
        [⟨.read, (kind.descriptor call.place).base + BitVec.ofNat 64 delta, 8⟩]) := by
  apply acquired_scheduled
  intro op member _ i inside
  have same := List.mem_singleton.mp member
  subst op
  change i < 8 at inside
  apply Or.inl
  cases kind with
  | source =>
    apply Or.inl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact containsOffset entry.sourceHeaderValid (by rw [entry.sourceHeaderSize]; change delta + i + 1 ≤ 16; omega)
      (by decide)
  | destination =>
    apply Or.inr
    apply Or.inl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact containsOffset entry.outputHeaderValid (by rw [entry.outputHeaderSize]; change delta + i + 1 ≤ 16; omega)
      (by decide)

private theorem span_owned {call : Invocation} (entry : Entry call) (kind : SpanKind) (past : List Event) :
    OwnsEvents (BorrowedByte call.place) past (spanSchedule call.place kind) := by
  have one := descriptor_acquired entry kind past 0 (by decide)
  have two := descriptor_acquired entry kind (past ++ [scheduled call.place.code kind.start
    [⟨.read, (kind.descriptor call.place).base, 8⟩]]) 8 (by decide)
  have offset : kind.start + 0 / 4 = kind.start := Nat.add_zero _
  simp only [offset, BitVec.add_zero] at one
  exact ⟨one, two, acquire_none _ _ _ _, trivial⟩

theorem prologue_owned {call : Invocation} (entry : Entry call) (past : List Event) :
    OwnsEvents (BorrowedByte call.place) past (prologueSchedule call.place) :=
  (span_owned entry .source past).append ((span_owned entry .destination _).append ⟨acquire_none _ _ _ _, trivial⟩)

theorem tag_owned {call : Invocation} (entry : Entry call) (past : List Event) {consumed : Nat}
    (within : consumed < call.place.source.size) :
    OwnsEvents (BorrowedByte call.place) past (tagSchedule call.place consumed) :=
  ⟨acquire_none _ _ _ _, acquired_source entry _ _ _ within, acquire_none _ _ _ _,
    acquire_none _ _ _ _, acquire_none _ _ _ _, trivial⟩

theorem range_owned (p : Placement) (past : List Event) (check : RangeCheck) :
    OwnsEvents (BorrowedByte p) past (rangeSchedule p.code check) :=
  ⟨acquire_none _ _ _ _, acquire_none _ _ _ _, trivial⟩

theorem status_owned (p : Placement) (past : List Event) (ok : Bool) :
    OwnsEvents (BorrowedByte p) past (statusSchedule p.code ok) :=
  ⟨acquire_none _ _ _ _, acquire_none _ _ _ _, trivial⟩

private theorem wideStart_owned (p : Placement) (past : List Event) (consumed width : Nat) :
    OwnsEvents (BorrowedByte p) past (wideStartSchedule p consumed width) := by
  unfold wideStartSchedule
  refine OwnsEvents.append (first := [scheduled p.code 48]) ⟨acquire_none _ _ _ _, trivial⟩ ?_
  refine (range_owned p _ .longField).append ?_
  split
  · exact ⟨acquire_none _ _ _ _, acquire_none _ _ _ _, trivial⟩
  · trivial

private theorem wideLoop_owned {call : Invocation} (entry : Entry call) (past : List Event) (count consumed : Nat)
    (available : consumed + count ≤ call.place.source.size) :
    OwnsEvents (BorrowedByte call.place) past (wideLoopSchedule call.place count consumed) := by
  induction count generalizing consumed past with
  | zero => trivial
  | succ count ih =>
    refine OwnsEvents.append (first := wideByteSchedule call.place consumed) ?_ (ih _ _ (by omega))
    exact ⟨acquired_source entry _ _ _ (by omega), acquire_none _ _ _ _, acquire_none _ _ _ _,
      acquire_none _ _ _ _, acquire_none _ _ _ _, acquire_none _ _ _ _, acquire_none _ _ _ _, trivial⟩

theorem wide_owned {call : Invocation} (entry : Entry call) (past : List Event) (consumed width : Nat) :
    OwnsEvents (BorrowedByte call.place) past (wideLengthSchedule call.place consumed width) := by
  unfold wideLengthSchedule
  refine (wideStart_owned call.place past consumed width).append ?_
  split
  next enough =>
    exact (wideLoop_owned entry _ _ _ enough).append ⟨acquire_none _ _ _ _, trivial⟩
  next _ => trivial

private theorem copy_one_owned {call : Invocation} (entry : Entry call) (past : List Event) (consumed : Nat) :
    OwnsEvents (BorrowedByte call.place) past (copyOneHeaderSchedule call.place consumed) := by
  unfold copyOneHeaderSchedule
  refine OwnsEvents.append (first := [scheduled call.place.code 132]) ⟨acquire_none _ _ _ _, trivial⟩ ?_
  split
  next within =>
    exact ⟨acquire_none _ _ _ _, acquire_none _ _ _ _, acquire_none _ _ _ _, acquire_none _ _ _ _,
      acquire_none _ _ _ _, acquired_source entry _ _ _ within, acquire_none _ _ _ _, acquire_none _ _ _ _,
      acquire_none _ _ _ _, trivial⟩
  next _ => trivial

private theorem copy_lane_owned {call : Invocation} (entry : Entry call) (past : List Event) (consumed : Nat)
    (lane : CopyLane) (within : consumed + lane.index < call.place.source.size) :
    OwnsEvents (BorrowedByte call.place) past (copyLaneSchedule call.place consumed lane) :=
  ⟨acquired_source entry _ _ _ within, acquire_none _ _ _ _, acquire_none _ _ _ _, trivial⟩

set_option maxHeartbeats 1800000 in
private theorem copy_wide_owned {call : Invocation} (entry : Entry call) (past : List Event) (consumed : Nat)
    (width : CopyWidth) : OwnsEvents (BorrowedByte call.place) past (copyWideHeaderSchedule call.place consumed width) := by
  unfold copyWideHeaderSchedule
  refine OwnsEvents.append (first := [scheduled call.place.code width.guard]) ⟨acquire_none _ _ _ _, trivial⟩ ?_
  split
  next within =>
    cases width
    · unfold copyWideFieldSchedule
      refine OwnsEvents.append (OwnsEvents.append ?_ (copy_lane_owned entry _ consumed .secondOfTwo ?_)) ?_
      · refine ⟨acquired_source entry _ _ _ ?_, trivial⟩
        change consumed + 2 ≤ call.place.source.size at within; omega
      · change consumed + 1 < call.place.source.size
        change consumed + 2 ≤ call.place.source.size at within; omega
      · exact ⟨acquire_none _ _ _ _, acquire_none _ _ _ _, trivial⟩
    · unfold copyWideFieldSchedule
      have enough : consumed + 4 ≤ call.place.source.size := within
      have one := fun past => copy_lane_owned entry past consumed .secondOfFour (by change consumed + 1 < _; omega)
      have two := fun past => copy_lane_owned entry past consumed .thirdOfFour (by change consumed + 2 < _; omega)
      have three := fun past => copy_lane_owned entry past consumed .fourthOfFour (by change consumed + 3 < _; omega)
      refine OwnsEvents.append (OwnsEvents.append ?_ (((one _).append (two _)).append (three _))) ?_
      · exact ⟨acquired_source entry _ _ _ (by omega), trivial⟩
      · exact ⟨acquire_none _ _ _ _, trivial⟩
  next _ => trivial

theorem copy_header_owned {call : Invocation} (entry : Entry call) (past : List Event) (consumed : Nat) (tag : UInt8) :
    OwnsEvents (BorrowedByte call.place) past (copyHeaderSchedule call.place consumed tag) := by
  unfold copyHeaderSchedule
  refine OwnsEvents.append (first := [scheduled call.place.code 126, scheduled call.place.code 128])
    ⟨acquire_none _ _ _ _, acquire_none _ _ _ _, trivial⟩ ?_
  split
  · exact copy_one_owned entry _ _
  · refine OwnsEvents.append (first := copyWideDispatchSchedule call.place.code)
      ⟨acquire_none _ _ _ _, acquire_none _ _ _ _, acquire_none _ _ _ _, acquire_none _ _ _ _, acquire_none _ _ _ _, trivial⟩ ?_
    split
    · exact copy_wide_owned entry _ _ .two
    · exact OwnsEvents.append (first := [scheduled call.place.code 202]) ⟨acquire_none _ _ _ _, trivial⟩
        (copy_wide_owned entry _ _ .four)

end Snappy.UncompressBlock.RISCV64
