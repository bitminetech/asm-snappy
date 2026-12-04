import SnappyProofs.FrameCompress.RISCV64ScopeFinish

noncomputable section

set_option maxRecDepth 8000

namespace Snappy.FrameCompress.RISCV64
open Snappy.Compress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Access Region containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containedAt containsSubregion)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)
local notation "WriteCovers" => Snappy.UncompressBlock.RISCV64.Covers

theorem writableByte {start : Invocation} (entry : Entry rawImage start)
    {address : Addr} {bytes i : Nat} (within : Writable start.place address bytes) (small : i < bytes) :
    Writable start.place (address + BitVec.ofNat 64 i) 1 := by
  rcases within with reserved | metadata | body | scratch
  · exact .inl (containedAt (entry.valid start.place.fullStack (by simp)) reserved small).2
  · obtain ⟨allowed, part⟩ := metadata
    exact .inr (.inl ⟨allowed, (containedAt (labelValid entry allowed) part small).2⟩)
  · obtain ⟨allowed, part⟩ := body
    exact .inr (.inr (.inl ⟨allowed, (containedAt (output_valid entry allowed) part small).2⟩))
  · obtain ⟨allowed, part⟩ := scratch
    exact .inr (.inr (.inr ⟨allowed, (containedAt (scratch_native entry allowed) part small).2⟩))

theorem traceReadsLocal {borrowed : Addr → Prop} {past trace : List Event}
    (owned : OwnsEvents borrowed past trace) {event : Event} {access : Access} {a : Addr}
    (step : event ∈ trace) (inside : access ∈ event) (read : access.kind = .read)
    (covers : Covers access a) : borrowed a ∨ WriteCovers (past ++ trace) a := by
  induction trace generalizing past with
  | nil => exact False.elim (List.not_mem_nil step)
  | cons current rest ih =>
    rcases List.mem_cons.mp step with rfl | later
    · obtain ⟨i, small, rfl⟩ := covers
      exact (owned.1 access inside read i small).imp id (fun written => written.extend)
    · simpa only [List.append_assoc, List.singleton_append] using ih owned.2 later

theorem priorStoreIsWritable {start : Invocation} (entry : Entry rawImage start)
    {trace : List Event} (ranges : TraceRanges start trace) {addr : Addr} (covered : WriteCovers trace addr) :
    Writable start.place addr 1 := by
  obtain ⟨event, listed, write, inEvent, kind, i, small, rfl⟩ := covered
  have grant := ranges event listed write inEvent
  unfold AccessWithin at grant
  rw [kind] at grant
  exact writableByte entry grant small

theorem scopedNoConflict {start : Invocation} (entry : Entry rawImage start)
    {trace : List Event} (scope : Scoped start [] trace) :
    ∀ event ∈ trace, ∀ access ∈ event, ∀ later, Concurrent start later →
      ¬∃ a, Covers access a ∧ Covers later a ∧ (access.kind = .write ∨ later.kind = .write) := by
  intro event own access inEvent later allowed conflict
  obtain ⟨addr, acquired, other, change⟩ := conflict
  obtain ⟨noWrite, noOther⟩ := allowed addr other
  have inside := scope.1 event own access inEvent
  unfold AccessWithin at inside
  cases kind : access.kind with
  | fetch =>
    have laterWrites : later.kind = .write := change.resolve_left (by rw [kind]; decide)
    rw [kind] at inside
    obtain ⟨region, whereFrom, valid⟩ := inside
    obtain ⟨i, small, rfl⟩ := acquired
    have gp := (containedAt (entry.valid _ (List.mem_append_left _ whereFrom)) valid small).2
    exact (noOther laterWrites).2 _ whereFrom gp
  | read =>
    have laterWrites : later.kind = .write := change.resolve_left (by rw [kind]; decide)
    have source : Borrowed start.place addr 1 ∨ WriteCovers trace addr := by
      simpa only [List.nil_append] using traceReadsLocal scope.2 own inEvent kind acquired
    exact source.elim (noOther laterWrites).1 (fun fromStore => noWrite (priorStoreIsWritable entry scope.1 fromStore))
  | write =>
    rw [kind] at inside
    obtain ⟨i, small, rfl⟩ := acquired
    exact noWrite (writableByte entry inside small)

theorem verifiedFootprint {start : Invocation} (entry : Entry rawImage start)
    {after : Cursor start} {trace : List Event} (ran : FrameReplay start after trace) :
    Footprint start (observed start after) trace := by
  have scope := frameScope entry ran
  exact ⟨ran.preservesMemory, scope.1, scope.2, ran.refusal, scopedNoConflict entry scope⟩

end Snappy.FrameCompress.RISCV64
