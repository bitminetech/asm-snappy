import SnappyProofs.FrameUncompress.RISCV64GrantsTrace

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Access Event Region instructionFetch site)
open Snappy.GetUncompressedLength.RISCV64 (containedAt)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents Acquired Covers)

theorem fetchNeverReads (addr : Addr) (width : Nat) (op : Access)
    (inside : op ∈ instructionFetch addr width) : op.kind = .fetch := by
  unfold instructionFetch at inside
  split at inside
  · obtain rfl := List.mem_singleton.mp inside
    rfl
  · split at inside
    · obtain rfl := List.mem_singleton.mp inside
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl <;> rfl

theorem wrapperOwned {start : Invocation} (entry : Entry start) (past : List Event) {offset width : Nat}
    (extent : offset + 4 ≤ 500) (data : List Access)
    (range : ∀ access ∈ data, InScope start.place access)
    (who : Acquired (BorrowedAt start.place) past data) :
    Owned start.place past [site start.place.code offset width data] := by
  have member : (⟨start.place.code, 500⟩ : Region) ∈ start.place.executable := by simp [Placement.executable]
  refine ⟨siteScope entry member extent range, ?_, trivial⟩
  intro access visible read i small
  rw [site] at visible
  rcases List.mem_append.mp visible with fetch | touch
  · rw [fetchNeverReads _ _ _ fetch] at read
    contradiction
  · exact who access touch read i small

theorem wrapperFetch {start : Invocation} (entry : Entry start) (past : List Event)
    {offset width : Nat} (extent : offset + 4 ≤ 500) :
    Owned start.place past [site start.place.code offset width] :=
  wrapperOwned entry past extent [] (fun _ empty => False.elim (List.not_mem_nil empty)) (fun _ empty =>
    False.elim (List.not_mem_nil empty))

theorem wrapperWrite {start : Invocation} (entry : Entry start) (past : List Event)
    {offset width : Nat} (extent : offset + 4 ≤ 500) (address : Addr) (size : Nat)
    (holds : Within start.place.mutable address size) :
    Owned start.place past [site start.place.code offset width [⟨.write, address, size⟩]] := by
  apply wrapperOwned entry past extent
  · intro access visible
    obtain rfl := List.mem_singleton.mp visible
    exact scopeBytes (fun _ item => entryMutable entry item) _ holds
  · intro access visible read
    obtain rfl := List.mem_singleton.mp visible
    contradiction

theorem wrapperBorrow {start : Invocation} (entry : Entry start) (past : List Event)
    {offset width : Nat} (extent : offset + 4 ≤ 500) (address : Addr) (size : Nat)
    (holds : ∀ i < size, BorrowedAt start.place (address + BitVec.ofNat 64 i)) :
    Owned start.place past [site start.place.code offset width [⟨.read, address, size⟩]] := by
  apply wrapperOwned entry past extent
  · intro access visible a byte
    obtain rfl := List.mem_singleton.mp visible
    obtain ⟨i, small, same⟩ := byte
    exact .inl (same.symm ▸ holds i small)
  · intro access visible _ i small
    obtain rfl := List.mem_singleton.mp visible
    exact .inl (holds i small)

theorem wrapperPrivateRead {start : Invocation} (entry : Entry start) (past : List Event)
    {offset width : Nat} (extent : offset + 4 ≤ 500) (address : Addr) (size : Nat)
    (holds : ∀ i < size, start.place.frame.contains (address + BitVec.ofNat 64 i) 1 ∨
      start.place.outputBytes.contains (address + BitVec.ofNat 64 i) 1)
    (initializes : ∀ i < size, Covers past (address + BitVec.ofNat 64 i)) :
    Owned start.place past [site start.place.code offset width [⟨.read, address, size⟩]] := by
  apply wrapperOwned entry past extent
  · intro access visible a byte
    obtain rfl := List.mem_singleton.mp visible
    obtain ⟨i, small, same⟩ := byte
    exact .inr (same.symm ▸ holds i small)
  · intro access visible _ i small
    obtain rfl := List.mem_singleton.mp visible
    exact .inr (initializes i small)

theorem coverStore {trace : List Event} {event : Event} {addr : Addr} {size : Nat}
    (ran : event ∈ trace) (stored : (⟨.write, addr, size⟩ : Access) ∈ event) {i : Nat} (small : i < size) :
    Covers trace (addr + BitVec.ofNat 64 i) :=
  ⟨event, ran, ⟨.write, addr, size⟩, stored, rfl, i, small, rfl⟩

theorem coverSiteStore {trace : List Event} {code addr : Addr} {pc width size i : Nat}
    (ran : site code pc width [⟨.write, addr, size⟩] ∈ trace) (small : i < size) :
    Covers trace (addr + BitVec.ofNat 64 i) :=
  coverStore ran (List.mem_append_right _ (by simp)) small

theorem frameReadLane {start : Invocation} (entry : Entry start) (slot : Fin 16) {i : Nat} (small : i < 8) :
    start.place.frame.contains (stackSlot start.place slot + BitVec.ofNat 64 i) 1 := by
  have member : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
  have bound := slot.isLt
  have whole := stackContained entry (offset := 8 * slot.val) (length := 8) (by omega)
  exact (containedAt (entryMutable entry member) whole small).2

theorem Owned.cons {p : Placement} {past : List Event} {head : Event} {tail : List Event}
    (opened : Owned p past [head]) (more : Owned p (past ++ [head]) tail) :
    Owned p past (head :: tail) :=
  opened.append more

theorem Owned.startLater {p : Placement} {before extra trace : List Event} (traceOwned : Owned p before trace) :
    Owned p (extra ++ before) trace :=
  ⟨traceOwned.1, traceOwned.2.enlarge (fun _ yes => yes)⟩

theorem readonlyScope {p : Placement} {prior trace : List Event} (range : Scoped p trace)
    (borrowed : ∀ row ∈ trace, ∀ op ∈ row, op.kind = .read →
      ∀ i < op.size, BorrowedAt p (op.address + BitVec.ofNat 64 i)) :
    Owned p prior trace :=
  ⟨range, OwnsEvents.noWritesNeeded borrowed⟩

theorem readAfterEarlier {p : Placement} {prior trace : List Event} (range : Scoped p trace)
    (authorized : ∀ row ∈ trace, ∀ op ∈ row, op.kind = .read →
      ∀ i < op.size, BorrowedAt p (op.address + BitVec.ofNat 64 i) ∨ Covers prior (op.address + BitVec.ofNat 64 i)) :
    Owned p prior trace := by
  refine ⟨range, ?_⟩
  induction trace generalizing prior with
  | nil => trivial
  | cons row tail ih =>
    change Acquired (BorrowedAt p) prior row ∧ OwnsEvents (BorrowedAt p) (prior ++ [row]) tail
    constructor
    · exact fun op member read i fits => authorized row (by simp) op member read i fits
    · apply ih (prior := prior ++ [row])
      · exact fun event mem => range event (List.mem_cons_of_mem _ mem)
      · intro event found op has read i valid
        exact (authorized event (List.mem_cons_of_mem _ found) op has read i valid).imp_right Covers.extend

theorem inheritBorrowing {borrowed newBorrowed : Addr → Prop} {prefixRows localPast trace : List Event}
    (replace : ∀ a, borrowed a → newBorrowed a ∨ Covers prefixRows a)
    (owned : OwnsEvents borrowed localPast trace) : OwnsEvents newBorrowed (prefixRows ++ localPast) trace := by
  induction trace generalizing localPast with
  | nil => trivial
  | cons row tail ih =>
    change Acquired newBorrowed (prefixRows ++ localPast) row ∧
      OwnsEvents newBorrowed ((prefixRows ++ localPast) ++ [row]) tail
    constructor
    · intro op member read j small
      rcases owned.1 op member read j small with visible | written
      · exact (replace _ visible).imp_right Covers.extend
      · exact .inr written.prepend
    · simpa only [List.append_assoc] using ih owned.2

theorem wordCovered {trace : List Event} {base : Addr}
    (coverFirst : ∀ i < 8, Covers trace (base + BitVec.ofNat 64 i))
    (coverSecond : ∀ i < 8, Covers trace (base + 8#64 + BitVec.ofNat 64 i))
    (address : Addr) (valid : (⟨base, 16⟩ : Region).valid)
    (inside : (⟨base, 16⟩ : Region).contains address 1) : Covers trace address := by
  let i := address.toNat - base.toNat
  have diff : i < 16 := by unfold i; unfold Region.contains at inside; dsimp at inside; omega
  have point : address = base + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [Snappy.GetUncompressedLength.RISCV64.byteOffsetNat valid (by exact diff)]
    unfold i
    change base.toNat ≤ address.toNat ∧ address.toNat + 1 ≤ base.toNat + 16 at inside
    change address.toNat = base.toNat + (address.toNat - base.toNat)
    omega
  by_cases lo : i < 8
  · exact point.symm ▸ coverFirst i lo
  · have high : i - 8 < 8 := by omega
    have split : base + 8#64 + BitVec.ofNat 64 (i - 8) = address := by
      rw [point, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr
      omega
    exact split ▸ coverSecond (i - 8) high

def StackWritten (p : Placement) (trace : List Event) (slot : Fin 16) : Prop :=
  ∀ i < 8, Covers trace (stackSlot p slot + BitVec.ofNat 64 i)

theorem StackWritten.extend {p : Placement} {trace tail : List Event} {slot : Fin 16}
    (stored : StackWritten p trace slot) : StackWritten p (trace ++ tail) slot :=
  fun i small => (stored i small).extend

theorem StackWritten.prepend {p : Placement} {trace front : List Event} {slot : Fin 16}
    (stored : StackWritten p trace slot) : StackWritten p (front ++ trace) slot :=
  fun i small => (stored i small).prepend

theorem stackReadOwned {start : Invocation} (entry : Entry start) (history : List Event)
    {offset width : Nat} (bounds : offset + 4 ≤ 500) (slot : Fin 16)
    (stored : StackWritten start.place history slot) :
    Owned start.place history [site start.place.code offset width [⟨.read, stackSlot start.place slot, 8⟩]] :=
  wrapperPrivateRead entry history bounds _ 8 (fun _ small => .inl (frameReadLane entry slot small)) stored

theorem stackWordPairCovered {start : Invocation} (entry : Entry start) {trace : List Event}
    (slot : Fin 16) (fits : slot.val + 1 < 16) (first : StackWritten start.place trace slot)
    (second : StackWritten start.place trace ⟨slot.val + 1, fits⟩) (address : Addr)
    (inside : (⟨stackSlot start.place slot, 16⟩ : Region).contains address 1) : Covers trace address := by
  have frame := entryMutable entry (region := start.place.frame) (by simp [Placement.mutable])
  have whole := stackContained entry (offset := 8 * slot.val) (length := 16) (by omega)
  have valid : (⟨stackSlot start.place slot, 16⟩ : Region).valid :=
    Snappy.Uncompress.RISCV64.containedRegionValid whole frame
  apply wordCovered first _ address valid inside
  intro i small
  rw [slotWordNext _ slot fits]
  exact second i small

end Snappy.FrameUncompress.RISCV64
