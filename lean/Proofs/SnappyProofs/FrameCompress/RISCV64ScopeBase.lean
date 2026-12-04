import SnappyProofs.FrameCompress.RISCV64Replay

noncomputable section

set_option maxRecDepth 8000

namespace Snappy.FrameCompress.RISCV64
open Snappy.Compress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Access Event Region instructionFetch containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion containedAt)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents Acquired)
local notation "WriteCovers" => Snappy.UncompressBlock.RISCV64.Covers

def TraceRanges (start : Invocation) (trace : List Event) : Prop :=
  ∀ event ∈ trace, ∀ access ∈ event, AccessWithin start access

theorem TraceRanges.nil (start : Invocation) : TraceRanges start [] :=
  fun _ no => False.elim (List.not_mem_nil no)

theorem TraceRanges.cons {start : Invocation} {head : Event} {tail : List Event}
    (first : ∀ a ∈ head, AccessWithin start a) (rest : TraceRanges start tail) :
    TraceRanges start (head :: tail) := by
  intro row selected a inside
  rcases List.mem_cons.mp selected with rfl | belongs
  · exact first a inside
  · exact rest row belongs a inside

theorem TraceRanges.append {start : Invocation} {a b : List Event}
    (first : TraceRanges start a) (second : TraceRanges start b) : TraceRanges start (a ++ b) := by
  intro event joined access inside
  exact (List.mem_append.mp joined).elim (fun x => first event x access inside) (fun x => second event x access inside)

theorem fetchRange {base : Addr} {size offset length : Nat}
    (valid : (⟨base, size⟩ : Region).valid) (room : offset + 4 ≤ size) :
    ∀ a ∈ instructionFetch (base + BitVec.ofNat 64 offset) length,
      a.kind = .fetch ∧ (⟨base, size⟩ : Region).contains a.address a.size := by
  intro access member
  unfold instructionFetch at member
  split at member
  · have selected := List.mem_singleton.mp member
    subst access
    exact ⟨rfl, containsOffset valid room (by decide : 0 < 4)⟩
  · split at member
    · have selected := List.mem_singleton.mp member
      subst access
      exact ⟨rfl, containsOffset valid (by change offset + 2 ≤ size; omega) (by decide : 0 < 2)⟩
    · rcases List.mem_cons.mp member with rfl | second
      · exact ⟨rfl, containsOffset valid (by change offset + 2 ≤ size; omega) (by decide : 0 < 2)⟩
      · have selected := List.mem_singleton.mp second
        subst access
        refine ⟨rfl, ?_⟩
        change (⟨base, size⟩ : Region).contains (base + BitVec.ofNat 64 offset + 2#64) 2
        rw [BitVec.add_assoc]
        change (⟨base, size⟩ : Region).contains (base + (BitVec.ofNat 64 offset + BitVec.ofNat 64 2)) 2
        rw [← BitVec.ofNat_add]
        exact containsOffset valid (by change offset + 2 + 2 ≤ size; omega) (by decide)

theorem siteRange {start : Invocation} (entry : Entry rawImage start)
    (offset width : Nat) (data : Event) (room : offset + 4 ≤ 464)
    (granted : ∀ a ∈ data, AccessWithin start a) :
    ∀ a ∈ Snappy.ReadLength.RISCV64.site start.place.code offset width data, AccessWithin start a := by
  intro a member
  unfold Snappy.ReadLength.RISCV64.site at member
  rcases List.mem_append.mp member with fetch | applied
  · have valid := entry.valid start.place.wrapperCode (by simp [Placement.executable])
    obtain ⟨kind, access⟩ := fetchRange valid room a fetch
    unfold AccessWithin
    rw [kind]
    exact ⟨start.place.wrapperCode, by simp [Placement.executable], access⟩
  · exact granted a applied

theorem noDataRange {start : Invocation} (entry : Entry rawImage start)
    (offset width : Nat) (room : offset + 4 ≤ 464) :
    ∀ a ∈ Snappy.ReadLength.RISCV64.site start.place.code offset width, AccessWithin start a :=
  siteRange entry offset width [] room (fun _ no => False.elim (List.not_mem_nil no))

theorem ScopeRange.reader {start : Invocation} (entry : Entry rawImage start)
    (offset width bytes : Nat) (address : Addr) (room : offset + 4 ≤ 464)
    (grant : Readable start.place address bytes) :
    ∀ a ∈ Snappy.ReadLength.RISCV64.site start.place.code offset width [⟨.read, address, bytes⟩],
      AccessWithin start a :=
  siteRange entry offset width _ room (fun _ one => (List.mem_singleton.mp one).symm ▸ grant)

theorem ScopeRange.writer {start : Invocation} (entry : Entry rawImage start)
    (offset width bytes : Nat) (address : Addr) (room : offset + 4 ≤ 464)
    (grant : Writable start.place address bytes) :
    ∀ a ∈ Snappy.ReadLength.RISCV64.site start.place.code offset width [⟨.write, address, bytes⟩],
      AccessWithin start a :=
  siteRange entry offset width _ room (fun _ one => (List.mem_singleton.mp one).symm ▸ grant)

def Scoped (start : Invocation) (past trace : List Event) : Prop :=
  TraceRanges start trace ∧ OwnsEvents (fun a => Borrowed start.place a 1) past trace

theorem Scoped.empty (start : Invocation) (past : List Event) : Scoped start past [] :=
  ⟨.nil _, trivial⟩

theorem Scoped.append {start : Invocation} {past first next : List Event}
    (a : Scoped start past first) (b : Scoped start (past ++ first) next) :
    Scoped start past (first ++ next) :=
  ⟨a.1.append b.1, a.2.append b.2⟩

theorem Scoped.singleton {start : Invocation} {past : List Event} {event : Event}
    (range : ∀ a ∈ event, AccessWithin start a)
    (ownership : Acquired (fun a => Borrowed start.place a 1) past event) :
    Scoped start past [event] :=
  ⟨.cons range (.nil _), ownership, trivial⟩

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

theorem scopedSite {start : Invocation} (entry : Entry rawImage start)
    (past : List Event) (offset width : Nat) (data : Event) (inside : offset + 4 ≤ 464)
    (range : ∀ a ∈ data, AccessWithin start a)
    (reads : Acquired (fun a => Borrowed start.place a 1) past data) :
    Scoped start past [Snappy.ReadLength.RISCV64.site start.place.code offset width data] := by
  apply Scoped.singleton (siteRange entry offset width data inside range)
  intro a membership kind i positive
  unfold Snappy.ReadLength.RISCV64.site at membership
  rcases List.mem_append.mp membership with emitted | applied
  · exact False.elim (fetchNeverReads emitted kind)
  · exact reads a applied kind i positive

theorem scopedPure {start : Invocation} (entry : Entry rawImage start)
    (past : List Event) (offset width : Nat) (inside : offset + 4 ≤ 464) :
    Scoped start past [Snappy.ReadLength.RISCV64.site start.place.code offset width] :=
  scopedSite entry past offset width [] inside (fun _ absent => False.elim (List.not_mem_nil absent))
    (fun _ absent => False.elim (List.not_mem_nil absent))

theorem scopedRead {start : Invocation} (entry : Entry rawImage start)
    (past : List Event) (offset width bytes : Nat) (address : Addr) (inside : offset + 4 ≤ 464)
    (range : Readable start.place address bytes)
    (owns : ∀ i < bytes, Borrowed start.place (address + BitVec.ofNat 64 i) 1 ∨ WriteCovers past (address + BitVec.ofNat 64 i)) :
    Scoped start past [Snappy.ReadLength.RISCV64.site start.place.code offset width [⟨.read, address, bytes⟩]] := by
  apply scopedSite entry past offset width _ inside
  · intro a member
    obtain rfl := List.mem_singleton.mp member
    exact range
  · intro a member _ i small
    obtain rfl := List.mem_singleton.mp member
    exact owns i small

theorem scopedWrite {start : Invocation} (entry : Entry rawImage start)
    (past : List Event) (offset width bytes : Nat) (address : Addr) (inside : offset + 4 ≤ 464)
    (range : Writable start.place address bytes) :
    Scoped start past [Snappy.ReadLength.RISCV64.site start.place.code offset width [⟨.write, address, bytes⟩]] := by
  apply scopedSite entry past offset width _ inside
  · intro a member
    obtain rfl := List.mem_singleton.mp member
    exact range
  · intro a member impossible
    obtain rfl := List.mem_singleton.mp member
    cases impossible

theorem coverWrite {p : Placement} {past : List Event} {offset width bytes : Nat} {address : Addr}
    (member : Snappy.ReadLength.RISCV64.site p.code offset width [⟨.write, address, bytes⟩] ∈ past)
    (i : Nat) (small : i < bytes) : WriteCovers past (address + BitVec.ofNat 64 i) := by
  let step := Snappy.ReadLength.RISCV64.site p.code offset width [⟨.write, address, bytes⟩]
  let op : Access := ⟨.write, address, bytes⟩
  refine ⟨step, member, op, ?_, rfl, i, small, rfl⟩
  unfold step Snappy.ReadLength.RISCV64.site
  exact List.mem_append_right _ (List.mem_singleton_self op)



end Snappy.FrameCompress.RISCV64
