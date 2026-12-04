import SnappyProofs.FrameUncompress.X86_64Memory

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region)

inductive OwnsRows (p : Placement) : List (List Access) → List (List Access) → Prop where
  | empty : OwnsRows p past []
  | step (current : ∀ operation ∈ row, Owned p past operation) (rest : OwnsRows p (past ++ [row]) tail) :
      OwnsRows p past (row :: tail)

theorem OwnsRows.append {p : Placement} {past head tail : List (List Access)}
    (first : OwnsRows p past head) (last : OwnsRows p (past ++ head) tail) : OwnsRows p past (head ++ tail) := by
  induction first with
  | empty => simpa only [List.nil_append, List.append_nil] using last
  | step current _ ih =>
    exact .step current (ih (by simpa only [List.append_assoc, List.singleton_append] using last))

theorem OwnsRows.atRow {p : Placement} {past trace : List (List Access)} (owns : OwnsRows p past trace)
    {head tail : List (List Access)} {row : List Access} (whereAt : trace = head ++ row :: tail) :
    ∀ operation ∈ row, Owned p (past ++ head) operation := by
  induction owns generalizing head with
  | empty => cases head <;> cases whereAt
  | @step first _ rest current next ih =>
    cases head with
    | nil =>
      cases whereAt
      simpa only [List.append_nil] using current
    | cons prev head =>
      obtain ⟨rfl, remaining⟩ := List.cons.inj whereAt
      simpa only [List.append_assoc, List.singleton_append] using ih remaining

private theorem capacityIsMutable {p : Placement} {address : Val} (capacity : (⟨p.output, 8⟩ : Region).contains address 1) :
    Within p.mutable address := by
  refine ⟨p.outputBytes, by simp [Placement.mutable], capacity.1, ?_⟩
  have bound := capacity.2
  change address.toNat + 1 ≤ p.output.toNat + max 8 p.capacity
  have enough := Nat.le_max_left 8 p.capacity
  change address.toNat + 1 ≤ p.output.toNat + 8 at bound
  omega

theorem noConflict {p : Placement} {past : List (List Access)} {operation external : Access}
    (localAccess : Owned p past operation) (foreignAccess : AllowedForeign p external) : ¬Conflict operation external := by
  rintro ⟨address, localByte, foreignByte, writes⟩
  have granted := localAccess address localByte
  obtain ⟨outside, readonly⟩ := foreignAccess address foreignByte
  rcases operation with ⟨kind, base, width⟩
  cases kind with
  | fetch =>
    exact readonly (writes.resolve_left (by intro absurd; cases absurd))
      (by obtain ⟨r, row, cell⟩ := granted; exact ⟨r, List.mem_append_left _ row, cell⟩)
  | read =>
    rcases granted with ⟨r, row, cell⟩ | capacity | ⟨stack | output, _⟩
    · exact readonly (writes.resolve_left (by intro absurd; cases absurd)) ⟨r, List.mem_append_right _ row, cell⟩
    · exact outside (capacityIsMutable capacity)
    · exact outside ⟨p.scratch, by simp [Placement.mutable], stack⟩
    · exact outside ⟨p.outputBytes, by simp [Placement.mutable], output⟩
  | write => exact outside granted

theorem ownsFootprint {start finish : Invocation} {trace : List (List Access)}
    (ownership : OwnsRows start.place [] trace) (memory : CellFrame start finish.cpu.mem) : Footprint start finish trace := by
  refine ⟨?_, memory⟩
  intro previous row later order operation used
  have within : Owned start.place previous operation := by
    simpa only [List.nil_append] using ownership.atRow order operation used
  exact ⟨within, fun _ => noConflict within⟩

def Written (history : List (List Access)) (address : Val) : Prop :=
  ∃ row ∈ history, ∃ store ∈ row, store.kind = .write ∧ AccessByte store address

theorem Written.before {history later : List (List Access)} {a : Val} (written : Written history a) :
    Written (history ++ later) a := by
  obtain ⟨row, inHistory, rest⟩ := written
  exact ⟨row, List.mem_append_left _ inHistory, rest⟩

theorem Written.after {history earlier : List (List Access)} {a : Val} (written : Written history a) :
    Written (earlier ++ history) a := by
  obtain ⟨row, inHistory, rest⟩ := written
  exact ⟨row, List.mem_append_right _ inHistory, rest⟩

theorem ownsFetch {start : Invocation} (entry : Entry start) {past : List (List Access)} {area : Region}
    (member : area ∈ start.place.codeRegions) {a : Val} {width : Nat} (bounds : area.contains a width) :
    Owned start.place past ⟨.fetch, a, width⟩ := by
  rintro address ⟨i, within, rfl⟩
  exact ⟨area, member, laneInRegion (entry.codeValid member) bounds within⟩

theorem ownsWrite {start : Invocation} (entry : Entry start) {past : List (List Access)} {area : Region}
    (member : area ∈ start.place.mutable) {a : Val} {width : Nat} (bounds : area.contains a width) :
    Owned start.place past ⟨.write, a, width⟩ := by
  rintro address ⟨i, within, rfl⟩
  exact ⟨area, member, laneInRegion (entry.mutableValid member) bounds within⟩

theorem ownsBorrowedRead {start : Invocation} (entry : Entry start) {past : List (List Access)} {area : Region}
    (member : area ∈ start.place.borrowed) {a : Val} {width : Nat} (bounds : area.contains a width) :
    Owned start.place past ⟨.read, a, width⟩ := by
  rintro address ⟨i, within, rfl⟩
  exact Or.inl ⟨area, member, laneInRegion (entry.borrowedValid member) bounds within⟩

theorem ownsReadback {start : Invocation} (entry : Entry start) {past : List (List Access)} {a : Val} {width : Nat}
    (fit : start.place.scratch.contains a width ∨ start.place.outputBytes.contains a width)
    (initialized : ∀ address, AccessByte ⟨.read, a, width⟩ address → Written past address) :
    Owned start.place past ⟨.read, a, width⟩ := by
  intro address lane
  refine Or.inr (Or.inr ⟨?_, initialized address lane⟩)
  obtain ⟨i, inside, rfl⟩ := lane
  rcases fit with scratch | output
  · exact Or.inl (laneInRegion (entry.mutableValid (by simp [Placement.mutable])) scratch inside)
  · exact Or.inr (laneInRegion (entry.mutableValid (by simp [Placement.mutable])) output inside)

theorem writtenSameSpan {past : List (List Access)} {row : List Access} {a : Val} {width : Nat}
    (foundRow : row ∈ past) (foundStore : (⟨.write, a, width⟩ : Access) ∈ row)
    {address : Val} (inside : AccessByte ⟨.read, a, width⟩ address) : Written past address :=
  ⟨row, foundRow, ⟨.write, a, width⟩, foundStore, rfl, inside⟩

theorem Owned.growHistory {p : Placement} {past later : List (List Access)} {operation : Access}
    (owns : Owned p past operation) (included : ∀ row ∈ past, row ∈ later) : Owned p later operation := by
  intro address inside
  have allowed := owns address inside
  cases observed : operation.kind with
  | fetch => rwa [observed] at allowed
  | write => rwa [observed] at allowed
  | read =>
    rw [observed] at allowed
    rcases allowed with borrowed | borrowedByte | ⟨mutable, row, inHistory, store⟩
    · exact .inl borrowed
    · exact .inr (.inl borrowedByte)
    · exact .inr (.inr ⟨mutable, row, included row inHistory, store⟩)

theorem OwnsRows.uniform {p : Placement} {past trace : List (List Access)}
    (every : ∀ row ∈ trace, ∀ op ∈ row, Owned p past op) : OwnsRows p past trace := by
  induction trace generalizing past with
  | nil => exact .empty
  | cons row tail ih =>
    refine .step (every row (.head _)) (ih ?_)
    intro row' member op used
    exact (every row' (.tail _ member) op used).growHistory (fun _ h => List.mem_append_left _ h)

theorem OwnsRows.prependHistory {p : Placement} {past trace : List (List Access)}
    (rows : OwnsRows p past trace) (prior : List (List Access)) : OwnsRows p (prior ++ past) trace := by
  induction rows with
  | empty => exact .empty
  | step valid _ ih =>
    apply OwnsRows.step
    · intro operation present a lane
      have admitted := valid operation present a lane
      cases kind : operation.kind with
      | fetch => rwa [kind] at admitted
      | write => rwa [kind] at admitted
      | read =>
        rw [kind] at admitted
        rcases admitted with borrowed | capacity | ⟨region, written⟩
        · exact .inl borrowed
        · exact .inr (.inl capacity)
        · exact .inr (.inr ⟨region, Written.after written⟩)
    · simpa only [List.append_assoc] using ih

end Snappy.FrameUncompress.X86_64
