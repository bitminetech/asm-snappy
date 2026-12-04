import SnappyProofs.FrameUncompress.X86_64Ownership
import SnappyProofs.FrameUncompress.X86_64CapacityPath
import SnappyProofs.FrameUncompress.X86_64Continue
import SnappyProofs.FrameUncompress.X86_64RawCopy

namespace Snappy.FrameUncompress.X86_64

set_option maxHeartbeats 3000000

open X86
open Snappy.ReadLength.X86_64 (Access Region containsOffset)
open Snappy.GetUncompressedLength.X86_64 (validSubregion)

theorem ownsWrapperFetch {start : Invocation} (entry : Entry start) {past : List (List Access)} {offset length : Nat}
    (fits : offset + length ≤ 567) (nonempty : 0 < length) :
    Owned start.place past ⟨.fetch, start.place.code + BitVec.ofNat 64 offset, length⟩ := by
  have loaded : start.place.wrapperCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
  exact ownsFetch entry loaded (containsOffset (entry.codeValid loaded) fits nonempty)

theorem ownsWrapperFetchAt {start : Invocation} (entry : Entry start)
    {past : List (List Access)} {offset : Val} {length : Nat}
    (fits : offset.toNat + length ≤ 567) (nonempty : 0 < length) :
    Owned start.place past ⟨.fetch, start.place.code + offset, length⟩ := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using ownsWrapperFetch entry (past := past) (offset := offset.toNat) fits nonempty

theorem ownsLocalStore {start : Invocation} (entry : Entry start) {past : List (List Access)} {offset width : Nat}
    (fits : offset + width ≤ 112) (nonempty : 0 < width) :
    Owned start.place past ⟨.write, start.place.frameStart + BitVec.ofNat 64 offset, width⟩ :=
  ownsWrite entry (by simp [Placement.mutable]) (localOwned entry fits nonempty)

theorem ownsLocalStoreAt {start : Invocation} (entry : Entry start)
    {past : List (List Access)} {offset : Val} {width : Nat}
    (fits : offset.toNat + width ≤ 112) (nonempty : 0 < width) :
    Owned start.place past ⟨.write, start.place.frameStart + offset, width⟩ := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using ownsLocalStore entry (past := past) (offset := offset.toNat) fits nonempty

theorem readStoredLocal {start : Invocation} (entry : Entry start) {past : List (List Access)} {offset width : Nat}
    (fits : offset + width ≤ 112) (nonempty : 0 < width)
    (initialized : ∀ address, AccessByte ⟨.read, start.place.frameStart + BitVec.ofNat 64 offset, width⟩ address →
      Written past address) :
    Owned start.place past ⟨.read, start.place.frameStart + BitVec.ofNat 64 offset, width⟩ :=
  ownsReadback entry (.inl (localOwned entry fits nonempty)) initialized

theorem ownsCapacityWord {start : Invocation} (entry : Entry start) {past : List (List Access)} :
    Owned start.place past ⟨.read, start.place.output, 8⟩ := by
  have writable : start.place.outputBytes ∈ start.place.mutable := by simp [Placement.mutable]
  have fits : start.place.outputBytes.contains start.place.output 8 :=
    ⟨Nat.le_refl _, Nat.add_le_add_left (Nat.le_max_left 8 start.place.capacity) _⟩
  let capacity : Region := ⟨start.place.output, 8⟩
  have valid := validSubregion (inner := capacity) (entry.mutableValid writable) fits
  rintro addr ⟨i, lane, rfl⟩
  exact .inr (.inl (laneInRegion valid (by exact ⟨Nat.le_refl _, Nat.le_refl _⟩) lane))

set_option maxRecDepth 25000 in
theorem ownsReturnWord {start : Invocation} (entry : Entry start) {past : List (List Access)} :
    Owned start.place past ⟨.read, start.place.frameStart + 112#64, 8⟩ := by
  exact ownsBorrowedRead entry (area := start.place.returnSlot) (by simp [Placement.borrowed])
    ⟨Nat.le_refl _, Nat.le_refl _⟩

def LocalWordWritten (p : Placement) (offset : Nat) (past : List (List Access)) : Prop :=
  ∀ address, AccessByte ⟨.read, p.frameStart + BitVec.ofNat 64 offset, 8⟩ address → Written past address

theorem LocalWordWritten.extend {p : Placement} {offset : Nat} {past : List (List Access)}
    (known : LocalWordWritten p offset past) (after : List (List Access)) : LocalWordWritten p offset (past ++ after) :=
  fun point lane => (known point lane).before

theorem storedLocal {p : Placement} {offset : Nat} {past : List (List Access)}
    (pc width : Nat)
    (found : fetchEvent p.code pc width ++ [⟨.write, p.frameStart + BitVec.ofNat 64 offset, 8⟩] ∈ past) :
    LocalWordWritten p offset past :=
  fun _ lane => writtenSameSpan found (List.mem_append_right _ List.mem_cons_self) lane

section

local macro "scope_row" : tactic =>
  `(tactic| (apply OwnsRows.step <;>
    try (intro access present; simp [fetchEvent] at present; (first | subst access | (rcases present with equal | equal <;> subst access)))))

set_option maxRecDepth 25000 in
theorem saveScope {start : Invocation} (entry : Entry start) (history : List (List Access)) :
    OwnsRows start.place history (saveTrace start.place.code (start.place.frameStart + 112#64)) := by
  unfold saveTrace
  have normalize (d n : Nat) (eq : 112 = d + n) :
      start.place.frameStart + 112#64 - BitVec.ofNat 64 d =
        start.place.frameStart + BitVec.ofNat 64 n := by
    have h := congrArg (BitVec.ofNat 64) eq
    rw [BitVec.ofNat_add] at h
    change 112#64 = _ at h
    rw [h]
    bv_omega
  rw [normalize 8 104 (by decide), normalize 16 96 (by decide), normalize 24 88 (by decide),
    normalize 32 80 (by decide), normalize 40 72 (by decide), normalize 48 64 (by decide)]
  repeat' scope_row
  all_goals first
    | exact OwnsRows.empty
    | apply ownsWrapperFetchAt entry <;> decide
    | apply ownsLocalStoreAt entry <;> decide
    | simpa only [BitVec.add_zero] using ownsWrapperFetch entry (offset := 0) (length := 1) (by decide) (by decide)

set_option maxRecDepth 25000 in
theorem argumentScope {start : Invocation} (entry : Entry start) (history : List (List Access)) :
    OwnsRows start.place history (argumentTrace start) := by
  unfold argumentTrace
  repeat' scope_row
  all_goals first
    | exact OwnsRows.empty
    | apply ownsWrapperFetchAt entry <;> decide
    | apply ownsLocalStoreAt entry <;> decide
    | exact ownsCapacityWord entry
    | exact ownsBorrowedRead entry (area := start.place.wantedWord) (by simp [Placement.borrowed])
        ⟨Nat.le_refl _, Nat.le_refl _⟩
    | apply ownsBorrowedRead entry (area := start.place.inputHeader) (by simp [Placement.borrowed])
      exact containsOffset (entry.borrowedValid (by simp [Placement.borrowed])) (by change _ ≤ 24; decide) (by decide)

set_option maxRecDepth 25000 in
theorem copyGateOwned {start : Invocation} (entry : Entry start) (w : CopyWidth) (past : List (List Access)) :
    OwnsRows start.place past (w.guardEvents start.place.code) := by
  cases w <;> unfold CopyWidth.guardEvents CopyWidth.guardPC CopyWidth.branchPC CopyWidth.checkWidth
  all_goals repeat' scope_row
  all_goals first | exact OwnsRows.empty | apply ownsWrapperFetchAt entry <;> decide

set_option maxRecDepth 25000 in
theorem copyIterationOwned {start : Invocation} (entry : Entry start) (w : CopyWidth) (past : List (List Access))
    {src dst : Val} (allowedSource : start.place.framedBytes.contains src w.size.bytes)
    (allowedDest : start.place.outputBytes.contains dst w.size.bytes) :
    OwnsRows start.place past (w.iterationEvents start.place.code src dst) := by
  have read {history} : Owned start.place history ⟨.read, src, w.size.bytes⟩ :=
    ownsBorrowedRead entry (by simp [Placement.borrowed]) allowedSource
  have write {history} : Owned start.place history ⟨.write, dst, w.size.bytes⟩ :=
    ownsWrite entry (by simp [Placement.mutable]) allowedDest
  unfold CopyWidth.iterationEvents
  apply OwnsRows.append (copyGateOwned entry w past)
  cases w <;> simp only [CopyWidth.advanceEvents, CopyWidth.backPC]
  all_goals try simp only [List.cons_append, List.nil_append]
  all_goals repeat' scope_row
  all_goals first
    | exact OwnsRows.empty
    | exact read
    | exact write
    | apply ownsWrapperFetchAt entry <;> decide

set_option maxRecDepth 25000 in
theorem copyLoopOwned {start : Invocation} (entry : Entry start) (w : CopyWidth) (n : Nat) (past : List (List Access))
    {src dst : Val} (allowedSource : start.place.framedBytes.contains src (w.size.bytes * n))
    (allowedDest : start.place.outputBytes.contains dst (w.size.bytes * n)) :
    OwnsRows start.place past (w.loopEvents start.place src dst n) := by
  induction n generalizing src dst past with
  | zero => exact copyGateOwned entry w past
  | succ n ih =>
    simp only [CopyWidth.loopEvents]
    have one : w.size.bytes ≤ w.size.bytes * (n + 1) := by rw [Nat.mul_succ]; omega
    have front := copyIterationOwned entry w past (copyRegionPrefix allowedSource one) (copyRegionPrefix allowedDest one)
    apply OwnsRows.append front
    have source := copyRegionTail (copySourceMapped entry) allowedSource one
    have dest := copyRegionTail (copyTargetMapped entry) allowedDest one
    exact ih _ (by simpa only [CopyWidth.stepAmount, Nat.mul_succ, Nat.add_sub_cancel] using source)
      (by simpa only [CopyWidth.stepAmount, Nat.mul_succ, Nat.add_sub_cancel] using dest)

set_option maxRecDepth 25000 in
theorem rawCopyOwned {start : Invocation} (entry : Entry start) (n : Nat) (past : List (List Access))
    {src dst : Val} (fromInput : start.place.framedBytes.contains src n)
    (toOutput : start.place.outputBytes.contains dst n) :
    OwnsRows start.place past (rawCopyEvents start.place src dst n) := by
  unfold rawCopyEvents
  have head : 8 * (n / 8) ≤ n := by omega
  have first := copyLoopOwned entry .word (n / 8) past (copyRegionPrefix fromInput head) (copyRegionPrefix toOutput head)
  have source := copyRegionTail (copySourceMapped entry) fromInput head
  have dest := copyRegionTail (copyTargetMapped entry) toOutput head
  have extra : n - 8 * (n / 8) = n % 8 := by omega
  rw [extra] at source dest
  exact first.append (copyLoopOwned entry .byte (n % 8) _
    (by simpa only [show CopyWidth.byte.size.bytes = 1 from rfl, Nat.one_mul] using source)
    (by simpa only [show CopyWidth.byte.size.bytes = 1 from rfl, Nat.one_mul] using dest))

end

end Snappy.FrameUncompress.X86_64
