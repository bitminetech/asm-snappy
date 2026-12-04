import SnappyProofs.FrameUncompress.ARM64NativeTrace

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

def BorrowedAccess (s : Invocation) (access : Access) : Prop :=
  (∃ region ∈ borrowedRegions s, region.contains ⟨access.base, access.bytes⟩) ∨
  (frameRegion s).contains ⟨access.base, access.bytes⟩ ∨
    (⟨s.output, 8⟩ : Region).contains ⟨access.base, access.bytes⟩

def MutableAccess (s : Invocation) (access : Access) : Prop :=
  ∃ region ∈ mutableRegions s, region.contains ⟨access.base, access.bytes⟩

def DataGrants (s : Invocation) (trace : List Access) : Prop :=
  ∀ access ∈ trace,
    (access.kind = .read → BorrowedAccess s access) ∧ (access.kind = .write → MutableAccess s access)

def NativeGrants (s : Invocation) (rows : List Row) : Prop := DataGrants s (NativeTrace rows)

theorem DataGrants.append {s : Invocation} {left right : List Access} (head : DataGrants s left)
    (tail : DataGrants s right) : DataGrants s (left ++ right) := by
  intro access observed
  exact (List.mem_append.mp observed).elim (head access) (tail access)

theorem NativeGrants.append {s : Invocation} {a b : List Row} (left : NativeGrants s a)
    (right : NativeGrants s b) : NativeGrants s (a ++ b) := by
  unfold NativeGrants
  rw [NativeTrace, List.flatMap_append]
  exact DataGrants.append left right

theorem nativeFetchAddress {origin : Invocation} {rows : List Row} {before after : State}
    (entry : Entry origin) (replay : WrapperSteps origin.code rows before after)
    {event : Access} (observed : event ∈ NativeTrace rows) (kind : event.kind = .fetch) :
    (wrapperRegion origin).contains ⟨event.base, event.bytes⟩ := by
  induction replay with
  | done _ => cases observed
  | @step rest before middle finish site pc image retired tail ih =>
    have recorded : event ∈ nativeRow (site, before) ∨ event ∈ NativeTrace rest :=
      List.mem_append.mp observed
    rcases recorded with first | later
    · have ordinary : event = ⟨.fetch, before.pc, 4⟩ := by
        cases opcode : decoded site with
        | none =>
          simp only [nativeRow, opcode, Option.map_none, Option.getD_none, List.not_mem_nil] at first
        | some op =>
          change event ∈ ((decoded site).map (nativeAccess before)).getD [] at first
          rw [opcode, Option.map_some, Option.getD_some] at first
          cases op <;>
            simp only [nativeAccess, Snappy.UncompressBlock.ARM64.instructionAccess,
              List.mem_cons, List.not_mem_nil, or_false] at first
          all_goals
            first
            | exact first
            | (rcases first with h | h
               · exact h
               · subst event
                 cases kind)
            | (rcases first with h | h | h
               · exact h
               · subst event
                 cases kind
               · subst event
                 cases kind)
      rw [ordinary, pc]
      exact wrapperAddressInImage entry site
    · exact ih later

private theorem nativeRead {origin : Invocation} (entry : Entry origin) {event : Access}
    (owned : BorrowedAccess origin event) {a : Addr} (touched : Touched event a) :
    BorrowedByte origin a ∨ StackByte origin a ∨ CapacityByte origin a := by
  rcases owned with ⟨region, declared, allowed⟩ | stack | word
  · exact .inl ⟨region, declared, touchesContained (entry.valid _ (by simp [declared])) allowed touched⟩
  · exact .inr (.inl (touchesContained (entry.valid _ (by simp [mutableRegions])) stack touched))
  · have valid : (⟨origin.output, 8⟩ : Region).valid := by
      have ending := entry.outputEnd
      change origin.output.toNat + max 8 origin.capacity < 2 ^ 64 at ending
      change origin.output.toNat + 8 ≤ 2 ^ 64
      omega
    exact .inr (.inr (touchesContained valid word touched))

theorem nativeGrantsOwned {origin : Invocation} {rows : List Row} {before after : State}
    (entry : Entry origin) (replay : WrapperSteps origin.code rows before after) (grants : NativeGrants origin rows)
    (earlier : List Access) : Owned origin earlier (NativeTrace rows) := by
  have every (event : Access) (observed : event ∈ NativeTrace rows) (past : List Access) :
      OwnsEvent origin past event := by
    intro a location
    have data := grants event observed
    cases kind : event.kind
    case fetch =>
      have fetch := nativeFetchAddress entry replay observed kind
      exact ⟨wrapperRegion origin, by simp [codeRegions],
        touchesContained (entry.valid _ (by simp [codeRegions])) fetch location⟩
    case read =>
      have visible := nativeRead entry (data.1 kind) location
      exact visible.elim Or.inl (fun rest => .inr (rest.elim Or.inl (fun cap => .inr (.inl cap))))
    case write =>
      obtain ⟨region, allowed, extent⟩ := data.2 kind
      exact ⟨region, allowed, touchesContained (entry.valid _ (by simp [allowed])) extent location⟩
  generalize NativeTrace rows = events at every ⊢
  induction events generalizing earlier with
  | nil => exact .stop _
  | cons event rest ih =>
    exact .step (every event (by simp) earlier)
      (ih _ (fun next occurs => every next (List.mem_cons_of_mem _ occurs)))

end Snappy.FrameUncompress.ARM64
