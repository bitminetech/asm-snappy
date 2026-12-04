import SnappyProofs.FrameUncompress.RISCV64LocalGrants
import SnappyProofs.FrameUncompress.RISCV64ChunkFront
import SnappyProofs.FrameUncompress.RISCV64IdentifierLoop

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

theorem emptyOwned (p : Placement) (history : List Event) : Owned p history [] :=
  ⟨fun _ empty => False.elim (List.not_mem_nil empty), trivial⟩

theorem encodedReadLane {start : Invocation} (entry : Entry start) (offset : Nat) (inside : offset < start.place.bytes.size) :
    BorrowedAt start.place (start.place.data + BitVec.ofNat 64 offset) :=
  .inl ⟨start.place.encoded, by simp [Placement.borrowed], payloadContained entry (length := 1) inside⟩

theorem wrapperReadByte {start : Invocation} (entry : Entry start) (history : List Event)
    {offset width : Nat} (extent : offset + 4 ≤ 500) (byte : Nat) (inside : byte < start.place.bytes.size) :
    Owned start.place history [site start.place.code offset width [⟨.read, start.place.data + BitVec.ofNat 64 byte, 1⟩]] := by
  apply wrapperBorrow entry history extent
  intro i small
  have zero : i = 0 := by omega
  rw [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact encodedReadLane entry byte inside

theorem gateOwned {start : Invocation} (entry : Entry start) (used produced : Nat) (history : List Event) :
    Owned start.place history (gateTrace start.place used produced) := by
  unfold gateTrace
  refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
  split
  · exact emptyOwned _ _
  · refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
    refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
    refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
    split
    · exact emptyOwned _ _
    · exact wrapperFetch entry _ (by decide)

theorem headersOwned {start : Invocation} (entry : Entry start) (used : Nat)
    (fit : used + 4 ≤ start.place.bytes.size) (history : List Event) :
    Owned start.place history (headerEvents start.place used) := by
  unfold headerEvents
  refine Owned.cons (wrapperReadByte entry _ (by decide) used (by omega)) ?_
  refine Owned.cons (wrapperReadByte entry _ (by decide) (used + 1) (by omega)) ?_
  refine Owned.cons (wrapperReadByte entry _ (by decide) (used + 2) (by omega)) ?_
  refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
  refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
  refine Owned.cons (wrapperReadByte entry _ (by decide) (used + 3) (by omega)) ?_
  exact Owned.cons (wrapperFetch entry _ (by decide)) (wrapperFetch entry _ (by decide))

theorem firstTagOwned {start : Invocation} (entry : Entry start) (used : Nat) (history : List Event) :
    Owned start.place history (firstTagEvents start.place used) := by
  unfold firstTagEvents
  refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
  split
  · exact Owned.cons (wrapperFetch entry _ (by decide)) (wrapperFetch entry _ (by decide))
  · exact emptyOwned _ _

theorem typeOwned {start : Invocation} (entry : Entry start) (history : List Event) :
    Owned start.place history (typeEvents start.place) :=
  Owned.cons (wrapperFetch entry _ (by decide)) (Owned.cons (wrapperFetch entry _ (by decide)) (wrapperFetch entry _ (by decide)))

theorem envelopeOwned {start : Invocation} (entry : Entry start) (used size : Nat) (history : List Event) :
    Owned start.place history (envelopeEvents start.place used size) := by
  unfold envelopeEvents
  refine Owned.cons (wrapperFetch entry _ (by decide)) (Owned.cons (wrapperFetch entry _ (by decide))
    (Owned.cons (wrapperFetch entry _ (by decide)) ?_))
  split
  · exact emptyOwned _ _
  · exact wrapperFetch entry _ (by decide)

theorem dispatchOwned {start : Invocation} (entry : Entry start) (tag : UInt8) (history : List Event) :
    Owned start.place history (dispatchEvents start.place tag) := by
  unfold dispatchEvents
  refine Owned.cons (wrapperFetch entry _ (by decide)) (Owned.cons (wrapperFetch entry _ (by decide)) ?_)
  split
  · exact emptyOwned _ _
  · refine Owned.cons (wrapperFetch entry _ (by decide)) (Owned.cons (wrapperFetch entry _ (by decide)) ?_)
    split
    · exact emptyOwned _ _
    · exact Owned.cons (wrapperFetch entry _ (by decide)) (wrapperFetch entry _ (by decide))

theorem frontOwned {start : Invocation} (entry : Entry start) (used produced : Nat) (tag : UInt8) (size : Nat)
    (history : List Event) : Owned start.place history (frontTrace start.place used produced tag size) := by
  unfold frontTrace
  refine (gateOwned entry used produced history).append ?_
  split
  · exact emptyOwned _ _
  · rename_i h
    have fits : used + 4 ≤ start.place.bytes.size := by
      have good : ¬start.place.bytes.size < used + 4 := fun bad => h (.inr bad)
      omega
    refine ((headersOwned entry used fits _).append (firstTagOwned entry used _)).append ?_
    split
    · exact emptyOwned _ _
    · refine (typeOwned entry _).append ?_
      split
      · exact emptyOwned _ _
      · refine (envelopeOwned entry used size _).append ?_
        split
        · exact emptyOwned _ _
        · exact dispatchOwned entry tag _

theorem identifierOwned {start : Invocation} (entry : Entry start) {payload i n : Nat}
    (ends : i + n = 6) (fits : payload + 6 ≤ start.place.bytes.size) (history : List Event) :
    Owned start.place history (identifierTrace start.place payload i n) := by
  induction n generalizing i history with
  | zero => exact emptyOwned _ _
  | succ n ih =>
    unfold identifierTrace
    have bound : identifierOffset i + 8 + 4 ≤ 500 := by unfold identifierOffset; omega
    have part : Owned start.place history (identifierEvents start.place payload i) := by
      unfold identifierEvents
      refine Owned.cons (wrapperReadByte entry _ (by omega) (payload + i) (by omega)) ?_
      exact Owned.cons (wrapperFetch entry _ (by omega)) (wrapperFetch entry _ (by omega))
    apply part.append
    split
    · exact ih (by omega) _
    · exact emptyOwned _ _

end Snappy.FrameUncompress.RISCV64
