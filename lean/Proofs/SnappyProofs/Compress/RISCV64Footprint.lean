import SnappyProofs.Compress.RISCV64ScopeFinish

noncomputable section

set_option maxRecDepth 8000

namespace Snappy.Compress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Access Region containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containedAt containsSubregion)
open Snappy.UncompressBlock.RISCV64 (Covers OwnsEvents)

theorem writableByte {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {address : Addr} {bytes i : Nat} (within : Writable start.place address bytes) (small : i < bytes) :
    Writable start.place (address + BitVec.ofNat 64 i) 1 := by
  rcases within with reserved | metadata | body | scratch
  · exact .inl (containedAt (entry.valid start.place.fullStack (by simp)) reserved small).2
  · obtain ⟨allowed, part⟩ := metadata
    have capacity : 24 ≤ start.place.outputCapacity := by
      have enough := allowed.2.2
      unfold requiredCapacity at enough
      omega
    exact .inr (.inl ⟨allowed, (containedAt (metadataGeometry entry capacity).1 part small).2⟩)
  · obtain ⟨allowed, part⟩ := body
    have capacity : 24 < start.place.outputCapacity := by
      have enough := allowed.2.2
      unfold requiredCapacity at enough
      omega
    exact .inr (.inr (.inl ⟨allowed, (containedAt (payloadValid entry capacity) part small).2⟩))
  · obtain ⟨allowed, part⟩ := scratch
    have valid : start.place.scratchTable.valid :=
      containedRegionValid (tableWithin entry allowed) (entry.valid start.place.scratch (by simp))
    exact .inr (.inr (.inr ⟨allowed, (containedAt valid part small).2⟩))

theorem traceReadsLocal {borrowed : Addr → Prop} {past trace : List Event}
    (owned : OwnsEvents borrowed past trace) {event : Event} {access : Access} {a : Addr}
    (step : event ∈ trace) (inside : access ∈ event) (read : access.kind = .read)
    (covers : Access.covers access a) : borrowed a ∨ Covers (past ++ trace) a := by
  induction trace generalizing past with
  | nil => exact False.elim (List.not_mem_nil step)
  | cons current rest ih =>
    rcases List.mem_cons.mp step with rfl | later
    · obtain ⟨i, small, rfl⟩ := covers
      exact (owned.1 access inside read i small).imp id (fun written => written.extend)
    · simpa only [List.append_assoc, List.singleton_append] using ih owned.2 later

theorem priorStoreIsWritable {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {trace : List Event} (ranges : TraceRanges raw start trace) {addr : Addr} (covered : Covers trace addr) :
    Writable start.place addr 1 := by
  obtain ⟨event, listed, write, inEvent, kind, i, small, rfl⟩ := covered
  have grant := ranges event listed write inEvent
  unfold AccessWithin at grant
  rw [kind] at grant
  exact writableByte entry grant small

theorem scopedNoConflict {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {trace : List Event} (scope : Scoped raw start [] trace) :
    ∀ event ∈ trace, ∀ access ∈ event, ∀ later, Concurrent raw start later →
      ¬∃ a, Access.covers access a ∧ Access.covers later a ∧ (access.kind = .write ∨ later.kind = .write) := by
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
    have source : Borrowed start.place addr 1 ∨ Covers trace addr := by
      simpa only [List.nil_append] using traceReadsLocal scope.2 own inEvent kind acquired
    exact source.elim (noOther laterWrites).1 (fun fromStore => noWrite (priorStoreIsWritable entry scope.1 fromStore))
  | write =>
    rw [kind] at inside
    obtain ⟨i, small, rfl⟩ := acquired
    exact noWrite (writableByte entry inside small)

theorem capacityWordUnchanged {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (after : Cursor start) :
    ∀ i < 8, UnchangedByte start.machine after.machine (start.place.output.base + BitVec.ofNat 64 i) := by
  have available := entry.outputGeometric.1
  have valid := entry.valid start.place.output (by simp)
  have allocation := allocationPairs entry
  have outScratch := (List.pairwise_cons.mp (List.pairwise_cons.mp allocation).2).1 start.place.scratch (by simp)
  intro i inside
  let address := start.place.output.base + BitVec.ofNat 64 i
  have belongs : start.place.output.contains address 1 := containsOffset valid (by omega) (by decide)
  have index : address.toNat = start.place.output.base.toNat + i := byteOffsetNat valid (by omega)
  apply after.raw
  intro granted
  rcases granted with stack | metadata | payload | scratch
  · exact separatedPoint (outputStackSeparate entry) belongs stack
  · have outputSize : 24 ≤ start.place.outputCapacity := by
      have capacity := metadata.1.2.2
      unfold requiredCapacity at capacity
      omega
    have addressBase := (metadataGeometry entry outputSize).2
    have metaStart := metadata.2.1
    change (metadataRegion start.place).base.toNat ≤ address.toNat at metaStart
    rw [addressBase, index] at metaStart
    omega
  · have enough := payload.1.2.2
    unfold requiredCapacity at enough
    have capacity := entry.outputGeometric.2
    have base : start.place.outputPayload.base.toNat = start.place.output.base.toNat + 24 :=
      byteOffsetNat valid (by omega : 24 < start.place.output.size)
    have stored := payload.2.1
    rw [base, index] at stored
    omega
  · exact separatedPoint outScratch belongs (containsSubregion (tableWithin entry scratch.1) scratch.2)

theorem completedFootprint {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (after : Cursor start)
    {trace : List Event} (scope : Scoped raw start [] trace) :
    Footprint raw start (start.withMachine after.machine) trace :=
  ⟨after.raw, capacityWordUnchanged entry after, scope.1, scope.2, scopedNoConflict entry scope⟩

end Snappy.Compress.RISCV64
