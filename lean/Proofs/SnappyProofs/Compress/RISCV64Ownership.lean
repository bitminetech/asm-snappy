import SnappyProofs.Compress.RISCV64ScopeBase

noncomputable section

namespace Snappy.Compress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Access Event instructionFetch)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents Covers Acquired)

def Scoped (raw : Encoder.Image) (start : Invocation) (past trace : List Event) : Prop :=
  TraceRanges raw start trace ∧ OwnsEvents (fun a => Borrowed start.place a 1) past trace

theorem Scoped.empty (raw : Encoder.Image) (start : Invocation) (past : List Event) : Scoped raw start past [] :=
  ⟨.nil _ _, trivial⟩

theorem Scoped.append {raw : Encoder.Image} {start : Invocation} {past first next : List Event}
    (a : Scoped raw start past first) (b : Scoped raw start (past ++ first) next) :
    Scoped raw start past (first ++ next) :=
  ⟨a.1.append b.1, a.2.append b.2⟩

theorem Scoped.singleton {raw : Encoder.Image} {start : Invocation} {past : List Event} {event : Event}
    (range : ∀ a ∈ event, AccessWithin raw start a)
    (ownership : Acquired (fun a => Borrowed start.place a 1) past event) :
    Scoped raw start past [event] :=
  ⟨.cons range (.nil _ _), ownership, trivial⟩

theorem fetchNeverReads {pc : Addr} {size : Nat} {a : Access} (found : a ∈ instructionFetch pc size) :
    a.kind ≠ .read := by
  unfold instructionFetch at found
  split at found
  · have chosen := List.mem_singleton.mp found
    subst a
    change Snappy.ReadLength.RISCV64.AccessKind.fetch ≠ .read; decide
  · split at found
    · have chosen := List.mem_singleton.mp found
      subst a
      change Snappy.ReadLength.RISCV64.AccessKind.fetch ≠ .read; decide
    · rcases List.mem_cons.mp found with rfl | secondary
      · change Snappy.ReadLength.RISCV64.AccessKind.fetch ≠ .read; decide
      · have chosen := List.mem_singleton.mp secondary
        subst a
        change Snappy.ReadLength.RISCV64.AccessKind.fetch ≠ .read; decide

theorem scopedSite {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (past : List Event) (offset width : Nat) (data : Event) (inside : offset + 4 ≤ 220)
    (range : ∀ a ∈ data, AccessWithin raw start a)
    (reads : Acquired (fun a => Borrowed start.place a 1) past data) :
    Scoped raw start past [Snappy.ReadLength.RISCV64.site start.place.code offset width data] := by
  apply Scoped.singleton (siteRange entry offset width data inside range)
  intro a membership kind i positive
  unfold Snappy.ReadLength.RISCV64.site at membership
  rcases List.mem_append.mp membership with emitted | applied
  · exact False.elim (fetchNeverReads emitted kind)
  · exact reads a applied kind i positive

theorem scopedPure {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (past : List Event) (offset width : Nat) (inside : offset + 4 ≤ 220) :
    Scoped raw start past [Snappy.ReadLength.RISCV64.site start.place.code offset width] :=
  scopedSite entry past offset width [] inside (fun _ absent => False.elim (List.not_mem_nil absent))
    (fun _ absent => False.elim (List.not_mem_nil absent))

theorem scopedRead {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (past : List Event) (offset width bytes : Nat) (address : Addr) (inside : offset + 4 ≤ 220)
    (range : Readable start.place address bytes)
    (owns : ∀ i < bytes, Borrowed start.place (address + BitVec.ofNat 64 i) 1 ∨ Covers past (address + BitVec.ofNat 64 i)) :
    Scoped raw start past [Snappy.ReadLength.RISCV64.site start.place.code offset width [⟨.read, address, bytes⟩]] := by
  apply scopedSite entry past offset width _ inside
  · intro a member
    obtain rfl := List.mem_singleton.mp member
    exact range
  · intro a member _ i small
    obtain rfl := List.mem_singleton.mp member
    exact owns i small

theorem scopedWrite {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (past : List Event) (offset width bytes : Nat) (address : Addr) (inside : offset + 4 ≤ 220)
    (range : Writable start.place address bytes) :
    Scoped raw start past [Snappy.ReadLength.RISCV64.site start.place.code offset width [⟨.write, address, bytes⟩]] := by
  apply scopedSite entry past offset width _ inside
  · intro a member
    obtain rfl := List.mem_singleton.mp member
    exact range
  · intro a member impossible
    obtain rfl := List.mem_singleton.mp member
    cases impossible

theorem OwnsEvents.pastTransfers {borrowed publicByte : Addr → Prop} {past earlier next : List Event}
    (borrowedFrom : ∀ a, borrowed a → publicByte a ∨ Covers past a)
    (owned : OwnsEvents borrowed earlier next) : OwnsEvents publicByte (past ++ earlier) next := by
  induction next generalizing earlier with
  | nil => trivial
  | cons now events ih =>
    refine ⟨?_, ?_⟩
    · intro access member kind i small
      have before := owned.1 access member kind i small
      rcases before with available | written
      · rcases borrowedFrom _ available with safe | held
        · exact .inl safe
        · exact .inr held.extend
      · exact .inr written.prepend
    · simpa only [List.append_assoc] using ih owned.2

theorem coverWrite {p : Placement} {past : List Event} {offset width bytes : Nat} {address : Addr}
    (member : Snappy.ReadLength.RISCV64.site p.code offset width [⟨.write, address, bytes⟩] ∈ past)
    (i : Nat) (small : i < bytes) : Covers past (address + BitVec.ofNat 64 i) := by
  let step := Snappy.ReadLength.RISCV64.site p.code offset width [⟨.write, address, bytes⟩]
  let op : Access := ⟨.write, address, bytes⟩
  refine ⟨step, member, op, ?_, rfl, i, small, rfl⟩
  unfold step Snappy.ReadLength.RISCV64.site
  exact List.mem_append_right _ (List.mem_singleton_self op)

end Snappy.Compress.RISCV64
