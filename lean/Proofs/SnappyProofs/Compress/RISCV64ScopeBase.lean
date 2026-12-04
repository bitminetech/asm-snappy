import SnappyProofs.Compress.RISCV64ExpectedCore
import SnappyProofs.Compress.RISCV64CalleeEntry

noncomputable section

set_option maxRecDepth 8000

namespace Snappy.Compress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Access Event Region instructionFetch containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion containedAt)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents Covers Acquired)

def TraceRanges (raw : Encoder.Image) (start : Invocation) (trace : List Event) : Prop :=
  ∀ event ∈ trace, ∀ access ∈ event, AccessWithin raw start access

theorem TraceRanges.nil (raw : Encoder.Image) (start : Invocation) : TraceRanges raw start [] :=
  fun _ no => False.elim (List.not_mem_nil no)

theorem TraceRanges.cons {raw : Encoder.Image} {start : Invocation} {head : Event} {tail : List Event}
    (first : ∀ a ∈ head, AccessWithin raw start a) (rest : TraceRanges raw start tail) :
    TraceRanges raw start (head :: tail) := by
  intro row selected a inside
  rcases List.mem_cons.mp selected with rfl | belongs
  · exact first a inside
  · exact rest row belongs a inside

theorem TraceRanges.append {raw : Encoder.Image} {start : Invocation} {a b : List Event}
    (first : TraceRanges raw start a) (second : TraceRanges raw start b) : TraceRanges raw start (a ++ b) := by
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

theorem siteRange {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (offset width : Nat) (data : Event) (room : offset + 4 ≤ 220)
    (granted : ∀ a ∈ data, AccessWithin raw start a) :
    ∀ a ∈ Snappy.ReadLength.RISCV64.site start.place.code offset width data, AccessWithin raw start a := by
  intro a member
  unfold Snappy.ReadLength.RISCV64.site at member
  rcases List.mem_append.mp member with fetch | applied
  · have valid := entry.valid _ (List.mem_append_left _ (wrapperListed (start := start) (image := raw)))
    obtain ⟨kind, access⟩ := fetchRange valid room a fetch
    unfold AccessWithin
    rw [kind]
    exact ⟨start.place.wrapperCode, wrapperListed, access⟩
  · exact granted a applied

theorem noDataRange {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (offset width : Nat) (room : offset + 4 ≤ 220) :
    ∀ a ∈ Snappy.ReadLength.RISCV64.site start.place.code offset width, AccessWithin raw start a :=
  siteRange entry offset width [] room (fun _ no => False.elim (List.not_mem_nil no))

theorem ScopeRange.reader {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (offset width bytes : Nat) (address : Addr) (room : offset + 4 ≤ 220)
    (grant : Readable start.place address bytes) :
    ∀ a ∈ Snappy.ReadLength.RISCV64.site start.place.code offset width [⟨.read, address, bytes⟩],
      AccessWithin raw start a :=
  siteRange entry offset width _ room (fun _ one => (List.mem_singleton.mp one).symm ▸ grant)

theorem ScopeRange.writer {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (offset width bytes : Nat) (address : Addr) (room : offset + 4 ≤ 220)
    (grant : Writable start.place address bytes) :
    ∀ a ∈ Snappy.ReadLength.RISCV64.site start.place.code offset width [⟨.write, address, bytes⟩],
      AccessWithin raw start a :=
  siteRange entry offset width _ room (fun _ one => (List.mem_singleton.mp one).symm ▸ grant)

theorem transferRanges {start : Invocation} {raw : Encoder.Image} {call : Encoder.Call}
    (transfer : Transfer start call) {trace : List Event}
    (observed : ∀ row ∈ trace, ∀ a ∈ row, Encoder.Within raw call a) :
    TraceRanges raw start trace := by
  intro row member a accessed
  have inside := observed row member a accessed
  cases h : a.kind
  · unfold AccessWithin
    rw [h]
    unfold Encoder.Within at inside
    rw [h, transfer.code] at inside
    exact ⟨start.place.rawCode raw, rawListed, inside⟩
  · unfold AccessWithin
    rw [h]
    unfold Encoder.Within at inside
    rw [h] at inside
    exact transferRead transfer inside
  · unfold AccessWithin
    rw [h]
    unfold Encoder.Within at inside
    rw [h] at inside
    exact transferWrite transfer inside

end Snappy.Compress.RISCV64
