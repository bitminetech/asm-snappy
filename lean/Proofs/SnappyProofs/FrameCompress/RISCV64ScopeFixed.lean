import SnappyProofs.FrameCompress.RISCV64ScopeBase

noncomputable section

set_option maxRecDepth 24000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event Region site containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion byteOffsetNat)
local notation "WriteCovers" => Snappy.UncompressBlock.RISCV64.Covers

def FrameWritten (p : Placement) (past : List Event) : Prop :=
  ∀ i < 9, ∀ j < 8, WriteCovers past (p.stackAt (8 * i) + BitVec.ofNat 64 j)

theorem FrameWritten.extend {p : Placement} {past : List Event} (saved : FrameWritten p past)
    (later : List Event) : FrameWritten p (past ++ later) :=
  fun i h j k => (saved i h j k).extend

theorem scopeStackStores {s : Invocation} (entry : Entry rawImage s) (past : List Event)
    (slots : List Nat) (bound : ∀ i ∈ slots, i < 9) : Scoped s past (slots.map (frameSaveEvent s.place)) := by
  induction slots generalizing past with
  | nil => exact Scoped.empty _ _
  | cons i later ih =>
    have small := bound i List.mem_cons_self
    have row : Scoped s past [frameSaveEvent s.place i] :=
      scopedWrite entry past (2 * (i + 1)) 2 8 (s.place.stackAt (8 * i)) (by omega)
        (.inl (stackWithin entry (by omega) (by decide)))
    exact row.append (ih _ (fun j h => bound j (List.mem_cons_of_mem _ h)))

private theorem inputWordLane {s : Invocation} (entry : Entry rawImage s) {position i : Nat}
    (fit : position + 8 ≤ 24) (lane : i < 8) :
    s.place.header.contains (s.place.input.base + BitVec.ofNat 64 position + BitVec.ofNat 64 i) 1 := by
  have valid : s.place.header.valid := by
    have full := entry.valid s.place.input (by simp)
    change s.place.input.base.toNat + 24 ≤ 2 ^ 64
    change s.place.input.base.toNat + s.place.input.size ≤ 2 ^ 64 at full
    have head := entry.inputGeometric.1
    have size := entry.inputGeometric.2.2
    omega
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact containsOffset valid (by change position + i + 1 ≤ 24; omega) (by decide)

private theorem scopeFront {s : Invocation} (entry : Entry rawImage s) (past : List Event) :
    Scoped s past (frontTrace s.place) := by
  have word (position : Nat) (valid : position + 8 ≤ 24) :
      Readable s.place (s.place.input.base + BitVec.ofNat 64 position) 8 := by
    have full := entry.valid s.place.input (by simp)
    have head : s.place.header.valid := by
      change s.place.input.base.toNat + 24 ≤ 2 ^ 64
      change s.place.input.base.toNat + s.place.input.size ≤ 2 ^ 64 at full
      have head := entry.inputGeometric.1
      have size := entry.inputGeometric.2.2
      omega
    exact .inl (.inl (containsOffset head (by exact valid) (by decide)))
  exact (scopedRead entry _ 20 4 8 (s.place.input.base + 8#64) (by decide) (word 8 (by decide))
    (fun i h => .inl (Or.inl (inputWordLane entry (position := 8) (by decide) h)))).append
    ((scopedPure entry _ 24 4 (by decide)).append
    ((scopedRead entry _ 28 4 8 (s.place.input.base + 16#64) (by decide) (word 16 (by decide))
      (fun i h => .inl (Or.inl (inputWordLane entry (position := 16) (by decide) h)))).append
    ((scopedPure entry _ 32 2 (by decide)).append (scopedPure entry _ 34 2 (by decide)))))

private theorem scopeScratch {s : Invocation} (entry : Entry rawImage s) (past : List Event) :
    Scoped s past (scratchGateTrace s.place) := by
  have full := entry.valid s.place.scratch (by simp)
  have minimum := entry.scratchGeometric.1
  have valid : s.place.scratchHeader.valid := by
    change s.place.scratch.base.toNat + 8 ≤ 2 ^ 64
    change s.place.scratch.base.toNat + s.place.scratch.size ≤ 2 ^ 64 at full
    omega
  have header : Readable s.place s.place.scratch.base 8 :=
    .inl (.inr (.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)))
  exact (scopedRead entry past 36 4 8 s.place.scratch.base (by decide) header
    (fun i lane => .inl (.inr (.inr (.inl (containsOffset valid (by change i + 1 ≤ 8; omega) (by decide))))))).append
    ((scopedPure entry _ 40 2 (by decide)).append
      ((scopedPure entry _ 42 4 (by decide)).append (scopedPure entry _ 46 4 (by decide))))

theorem scopeCapacity {s : Invocation} (entry : Entry rawImage s) (past : List Event) :
    Scoped s past (capacityTrace s.place) := by
  have prologue := (scopedPure entry past 0 2 (by decide)).append
    (scopeStackStores entry _ (List.range 9) (fun _ h => List.mem_range.mp h))
  have atFront := prologue.append (scopeFront entry _)
  have afterScratch := atFront.append (scopeScratch entry _)
  unfold capacityTrace
  apply afterScratch.append
  split
  · exact Scoped.empty _ _
  · have full := entry.valid s.place.output (by simp)
    have minimum := entry.outputGeometric.1
    have valid : (⟨s.place.output.base,8⟩ : Region).valid := by
      change s.place.output.base.toNat + 8 ≤ 2 ^ 64
      change s.place.output.base.toNat + s.place.output.size ≤ 2 ^ 64 at full
      omega
    have header : Readable s.place s.place.output.base 8 :=
      .inl (.inr (.inr (.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))))
    refine Scoped.append (first := linearTrace s.place.code 50 limitOps) ?_ ?_
    · exact (scopedPure entry _ 50 2 (by decide)).append
        ((scopedPure entry _ 52 2 (by decide)).append ((scopedPure entry _ 54 2 (by decide)).append
        ((scopedPure entry _ 56 4 (by decide)).append ((scopedPure entry _ 60 2 (by decide)).append
        ((scopedPure entry _ 62 2 (by decide)).append (scopedPure entry _ 64 2 (by decide)))))))
    · unfold outputGateTrace
      refine Scoped.append (first := [site s.place.code 66 4 [⟨.read,s.place.output.base,8⟩],
        site s.place.code 70 2, site s.place.code 72 4]) ?_ ?_
      · exact (scopedRead entry _ 66 4 8 s.place.output.base (by decide) header
          (fun i lane => .inl (.inr (.inr (.inr (.inl (containsOffset valid
            (by change i + 1 ≤ 8; omega) (by decide)))))))).append
          ((scopedPure entry _ 70 2 (by decide)).append (scopedPure entry _ 72 4 (by decide)))
      · split
        · exact Scoped.empty _ _
        · exact (scopedPure entry _ 76 4 (by decide)).append (scopedPure entry _ 80 4 (by decide))

theorem capacityFrameWritten (p : Placement) : FrameWritten p (capacityTrace p) := by
  intro i small j lane
  apply coverWrite (p := p) (address := p.stackAt (8 * i)) (offset := 2 * (i + 1)) (width := 2)
    (bytes := 8) (i := j) _ lane
  unfold capacityTrace
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_cons_of_mem
  exact List.mem_map_of_mem (List.mem_range.mpr small)

theorem scopeRestore {s : Invocation} (entry : Entry rawImage s)
    (past : List Event) (saved : FrameWritten s.place past) : Scoped s past (returnTrace s.place) := by
  have loads (indices : List Nat) (inside : ∀ i ∈ indices, i < 9)
      {written : List Event} (frame : FrameWritten s.place written) :
      Scoped s written (indices.map (restoreEvent s.place)) := by
    induction indices generalizing written with
    | nil => exact Scoped.empty _ _
    | cons i rest ih =>
      have hi := inside i List.mem_cons_self
      have stack : Readable s.place (s.place.stackAt (8 * i)) 8 :=
        .inr (.inl (stackWithin entry (by omega : 8 * i + 8 ≤ 112) (by decide)))
      refine (scopedRead entry written (440 + 2 * i) 2 8 (s.place.stackAt (8 * i)) (by omega)
        stack (fun j small => .inr (frame i hi j small))).append ?_
      exact ih (fun j belongs => inside j (List.mem_cons_of_mem _ belongs)) (frame.extend _)
  exact (loads (List.range 9) (fun _ h => List.mem_range.mp h) saved).append
    ((scopedPure entry _ 458 2 (by decide)).append (scopedPure entry _ 460 2 (by decide)))

theorem scopeRefusal {s : Invocation} (entry : Entry rawImage s) :
    Scoped s [] (capacityTrace s.place ++ refusalTrace s.place) :=
  (scopeCapacity entry []).append ((scopedPure entry _ 438 2 (by decide)).append
    (scopeRestore entry _ ((capacityFrameWritten s.place).extend _)))

end Snappy.FrameCompress.RISCV64
