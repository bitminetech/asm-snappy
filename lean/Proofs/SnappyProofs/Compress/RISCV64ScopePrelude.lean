import SnappyProofs.Compress.RISCV64ScopeFixed

noncomputable section

namespace Snappy.Compress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event containsOffset)
open Snappy.UncompressBlock.RISCV64 (Covers)

def FrameWritten (p : Placement) (past : List Event) : Prop :=
  ∀ i < 9, ∀ j < 8, Covers past (p.stackAt (8 * i) + BitVec.ofNat 64 j)

def CursorWritten (p : Placement) (past : List Event) : Prop :=
  ∀ i < 8, Covers past (p.stackAt 80 + BitVec.ofNat 64 i)

theorem headerFrameWritten (p : Placement) : FrameWritten p (headerTrace p) := by
  intro i inside j small
  apply coverWrite (p := p) (address := p.stackAt (8 * i)) (offset := 2 * (i + 1)) (width := 2) (bytes := 8) (i := j) _ small
  unfold headerTrace prologueTrace
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_cons_of_mem
  exact List.mem_map_of_mem (List.mem_range.mpr inside)

theorem FrameWritten.extend {p : Placement} {past : List Event} (saved : FrameWritten p past)
    (later : List Event) : FrameWritten p (past ++ later) :=
  fun i h j k => (saved i h j k).extend

theorem CursorWritten.extend {p : Placement} {past : List Event} (saved : CursorWritten p past)
    (later : List Event) : CursorWritten p (past ++ later) :=
  fun i hi => (saved i hi).extend

theorem scopedStart {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (past : List Event) :
    Scoped raw start past (startTrace start.place) :=
  ((scopedHeader entry past).append (scopedScratch entry _)).append (scopedSizingWindow entry _)

theorem scopedVarint {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (past : List Event) (fuel n : Nat) (address : Addr)
    (grants : ∀ i < fuel, Writable start.place (address + BitVec.ofNat 64 i) 1) :
    Scoped raw start past (scheduleVarint start.place fuel n address) := by
  induction fuel generalizing past n address with
  | zero => exact Scoped.empty _ _ _
  | succ fuel ih =>
    have first := (scopedPure entry past 94 4 (by decide)).append (scopedPure entry _ 98 4 (by decide))
    change Scoped raw start past (varintTestTrace start.place) at first
    have write : Writable start.place address 1 := by simpa using grants 0 (by omega)
    unfold scheduleVarint
    apply first.append
    split
    · exact (scopedWrite entry _ 118 4 1 address (by decide) write).append (scopedPure entry _ 122 2 (by decide))
    · have body : Scoped raw start (past ++ varintTestTrace start.place) (varintMoreTrace start.place address) :=
        (scopedPure entry _ 102 4 (by decide)).append
          ((scopedWrite entry _ 106 4 1 address (by decide) write).append
            ((scopedPure entry _ 110 2 (by decide)).append ((scopedPure entry _ 112 4 (by decide)).append
               (scopedPure entry _ 116 2 (by decide)))))
      apply body.append
      apply ih
      intro i fits
      rw [BitVec.add_assoc]
      change Writable start.place (address + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)) 1
      rw [← BitVec.ofNat_add]
      exact grants (1 + i) (by omega)

theorem scopedPrefix {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (past : List Event) (allowed : ProducesOutput start.place) :
    Scoped raw start past (prefixSchedule start.place) := by
  have init : Scoped raw start past (varintStartTrace start.place) :=
    (scopedPure entry past 74 2 (by decide)).append ((scopedPure entry _ 88 4 (by decide)).append
      (scopedPure entry _ 92 2 (by decide)))
  have body := scopedVarint entry (past ++ varintStartTrace start.place) 5 start.place.bytes.length start.place.outputPayload.base (prefixSlots entry allowed)
  have cursor : Writable start.place (start.place.stackAt 80) 8 :=
    .inl (stackWithin entry (by decide : 80 + 8 ≤ 112) (by decide))
  exact (init.append body).append ((scopedWrite entry _ 124 2 8 (start.place.stackAt 80) (by decide) cursor).append
    (scopedPure entry _ 126 2 (by decide)))

theorem prefixCursorWritten (p : Placement) (past : List Event) :
    CursorWritten p (past ++ prefixSchedule p) := by
  intro i inside
  apply coverWrite (p := p) (address := p.stackAt 80) (offset := 124) (width := 2) (bytes := 8) (i := i) _ inside
  unfold prefixSchedule
  exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)

theorem scopedRestore {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (past : List Event) (saved : FrameWritten start.place past) : Scoped raw start past (returnTrace start.place) := by
  have loads (indices : List Nat) (inside : ∀ i ∈ indices, i < 9)
      {written : List Event} (frame : FrameWritten start.place written) :
      Scoped raw start written (indices.map (restoreEvent start.place)) := by
    induction indices generalizing written with
    | nil => exact Scoped.empty _ _ _
    | cons i rest ih =>
      have hi := inside i List.mem_cons_self
      have stack : Readable start.place (start.place.stackAt (8 * i)) 8 :=
        .inr (.inl (stackWithin entry (by omega : 8 * i + 8 ≤ 112) (by decide)))
      refine (scopedRead entry written (196 + 2 * i) 2 8 (start.place.stackAt (8 * i)) (by omega)
        stack (fun j small => .inr (frame i hi j small))).append ?_
      exact ih (fun j belongs => inside j (List.mem_cons_of_mem _ belongs)) (frame.extend _)
  exact (loads (List.range 9) (fun _ h => List.mem_range.mp h) saved).append
    ((scopedPure entry _ 214 2 (by decide)).append (scopedPure entry _ 216 2 (by decide)))

theorem scopedRefusalTail {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (past : List Event) (saved : FrameWritten start.place past)
    (tooLarge : Bool) : Scoped raw start past (refusalTrace start.place tooLarge) := by
  cases tooLarge
  · exact ((scopedPure entry past 190 2 (by decide)).append (scopedPure entry _ 192 2 (by decide))).append
      (scopedRestore entry _ (saved.extend _))
  · exact (scopedPure entry past 194 2 (by decide)).append (scopedRestore entry _ (saved.extend _))

theorem scopedRefusal {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    Scoped raw start [] (knownRefusalTrace start.place) := by
  unfold knownRefusalTrace
  apply (scopedHeader entry []).append
  have saved : FrameWritten start.place ([] ++ headerTrace start.place) := headerFrameWritten _
  split
  · exact scopedRefusalTail entry _ saved true
  · apply (scopedScratch entry _).append
    split
    · exact scopedRefusalTail entry _ (saved.extend _) false
    · exact (scopedSizingWindow entry _).append (scopedRefusalTail entry _ ((saved.extend _).extend _) false)

end Snappy.Compress.RISCV64
