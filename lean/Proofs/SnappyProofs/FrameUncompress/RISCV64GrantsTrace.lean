import SnappyProofs.FrameUncompress.RISCV64Scope
import SnappyProofs.FrameUncompress.RISCV64Expected

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Access Event Region instructionFetch site containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containedAt)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents Acquired Covers)

def BorrowedAt (p : Placement) (address : Addr) : Prop :=
  Within p.borrowed address 1 ∨ (⟨p.output, 8⟩ : Region).contains address 1

def InScope (p : Placement) (operation : Access) : Prop :=
  ∀ address, AccessByte operation address →
    match operation.kind with
    | .fetch => Within p.executable address 1
    | .write => Within p.mutable address 1
    | .read => BorrowedAt p address ∨ p.frame.contains address 1 ∨ p.outputBytes.contains address 1

def Scoped (p : Placement) (trace : List Event) : Prop :=
  ∀ row ∈ trace, ∀ operation ∈ row, InScope p operation

def Owned (p : Placement) (prior trace : List Event) : Prop :=
  Scoped p trace ∧ OwnsEvents (BorrowedAt p) prior trace

theorem Scoped.append {p : Placement} {left right : List Event} (a : Scoped p left) (b : Scoped p right) :
    Scoped p (left ++ right) := fun _ member => (List.mem_append.mp member).elim (a _) (b _)

theorem Owned.append {p : Placement} {past left right : List Event}
    (a : Owned p past left) (b : Owned p (past ++ left) right) : Owned p past (left ++ right) :=
  ⟨a.1.append b.1, a.2.append b.2⟩

theorem scopeBytes {regions : List Region}
    (valid : ∀ r ∈ regions, r.valid) (operation : Access)
    (owns : Within regions operation.address operation.size) :
    ∀ a, AccessByte operation a → Within regions a 1 := by
  intro a byte
  obtain ⟨r, member, all⟩ := owns
  obtain ⟨i, small, same⟩ := byte
  exact ⟨r, member, same.symm ▸ (containedAt (valid r member) all small).2⟩

private theorem fetchClause {start : Invocation} (entry : Entry start) {r : Region}
    (member : r ∈ start.place.executable) {offset width : Nat} (fits : offset + 4 ≤ r.size)
    {operation : Access} (observed : operation ∈ instructionFetch (r.base + BitVec.ofNat 64 offset) width) :
    InScope start.place operation := by
  let pc := r.base + BitVec.ofNat 64 offset
  have valid := entryExecutable entry member
  have covers (startOffset range : Nat) (room : startOffset + range ≤ r.size) (nonzero : 0 < range) :
      ∀ a, AccessByte ⟨.fetch, r.base + BitVec.ofNat 64 startOffset, range⟩ a →
        Within start.place.executable a 1 := by
    intro a byte
    obtain ⟨i, inside, exactAddr⟩ := byte
    exact ⟨r, member, exactAddr.symm ▸ (containedAt valid (containsOffset valid room nonzero) inside).2⟩
  unfold instructionFetch at observed
  split at observed
  · obtain rfl := List.mem_singleton.mp observed
    exact covers offset 4 fits (by decide)
  · split at observed
    · obtain rfl := List.mem_singleton.mp observed
      exact covers offset 2 (by omega) (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at observed
      rcases observed with rfl | rfl
      · exact covers offset 2 (by omega) (by decide)
      · have shift : r.base + BitVec.ofNat 64 offset + 2#64 = r.base + BitVec.ofNat 64 (offset + 2) := by
          rw [BitVec.add_assoc, BitVec.ofNat_add]
        change InScope start.place ⟨.fetch, r.base + BitVec.ofNat 64 offset + 2#64, 2⟩
        rw [shift]
        exact covers (offset + 2) 2 (by omega) (by decide)

theorem siteScope {start : Invocation} (entry : Entry start) {region : Region}
    (member : region ∈ start.place.executable) {offset width : Nat} (fits : offset + 4 ≤ region.size)
    {data : List Access} (dataScope : ∀ op ∈ data, InScope start.place op) :
    Scoped start.place [site region.base offset width data] := by
  intro row only op there
  have same := List.mem_singleton.mp only
  rw [same, site] at there
  exact (List.mem_append.mp there).elim (fetchClause entry member fits) (dataScope _)

private theorem grantedAt {p : Placement} {past : List Event} {row : Event}
    (range : ∀ op ∈ row, InScope p op) (owner : Acquired (BorrowedAt p) past row) :
    ∀ op ∈ row, Granted p past op := by
  intro op member addr byte
  have scope := range op member addr byte
  cases kind : op.kind with
  | fetch => simpa only [kind] using scope
  | write => simpa only [kind] using scope
  | read =>
    change Within p.borrowed addr 1 ∨ (⟨p.output, 8⟩ : Region).contains addr 1 ∨
      (p.frame.contains addr 1 ∨ p.outputBytes.contains addr 1) ∧ _
    have mapBorrowed : BorrowedAt p addr →
        Within p.borrowed addr 1 ∨ (⟨p.output, 8⟩ : Region).contains addr 1 ∨
        (p.frame.contains addr 1 ∨ p.outputBytes.contains addr 1) ∧
          ∃ row ∈ past, ∃ written ∈ row, written.kind = .write ∧ AccessByte written addr :=
      fun h => h.elim .inl (fun cap => .inr (.inl cap))
    rw [kind] at scope
    rcases scope with borrow | internal
    · exact mapBorrowed borrow
    · obtain ⟨i, size, atAddr⟩ := byte
      rcases owner op member kind i size with borrowed | prior
      · exact mapBorrowed (atAddr.symm ▸ borrowed)
      · obtain ⟨previous, seen, write, listed, stores, j, fits, previousAt⟩ := prior
        exact .inr (.inr ⟨internal, previous, seen, write, listed, stores, j, fits, atAddr.trans previousAt⟩)

theorem ownedAt {p : Placement} {earlier trace : List Event} (owned : Owned p earlier trace) :
    ∀ prior row later, trace = prior ++ row :: later → ∀ op ∈ row, Granted p (earlier ++ prior) op := by
  intro prior
  induction prior generalizing earlier trace with
  | nil =>
    intro row later same
    subst trace
    simpa only [List.append_nil] using grantedAt (owned.1 row (List.mem_cons_self)) owned.2.1
  | cons head prior ih =>
    intro row later split
    subst trace
    have remaining : Owned p (earlier ++ [head]) (prior ++ row :: later) :=
      ⟨fun r member => owned.1 r (List.mem_cons_of_mem _ member), owned.2.2⟩
    have agreed := ih remaining row later rfl
    simpa only [List.append_assoc, List.singleton_append] using agreed

theorem noForeignConflict {p : Placement} {seen : List Event} {op other : Access}
    (owned : Granted p seen op) (foreign : AllowedForeign p other) : ¬Conflict op other := by
  rintro ⟨a, operation, external, writes⟩
  have actual := owned a operation
  obtain ⟨outside, readonly⟩ := foreign a external
  rcases writes with ownWrite | otherWrite
  · rw [ownWrite] at actual
    exact outside actual
  · specialize readonly otherWrite
    cases kind : op.kind with
    | fetch =>
      rw [kind] at actual
      obtain ⟨region, listed, within⟩ := actual
      exact readonly ⟨_, List.mem_append_left _ listed, within⟩
    | write =>
      rw [kind] at actual
      exact outside actual
    | read =>
      rw [kind] at actual
      rcases actual with ⟨r, mem, lane⟩ | capacity | ⟨inside, temporal⟩
      · exact readonly ⟨r, List.mem_append_right _ mem, lane⟩
      · apply outside
        refine ⟨p.outputBytes, by simp [Placement.mutable], ?_⟩
        change p.output.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ p.output.toNat + max 8 p.capacity
        change p.output.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ p.output.toNat + 8 at capacity
        omega
      · rcases inside with h | h
        · exact outside ⟨p.frame, by simp [Placement.mutable], h⟩
        · exact outside ⟨p.outputBytes, by simp [Placement.mutable], h⟩

theorem traceFootprint {start : Invocation} (after : Cursor start) {trace : List Event}
    (owned : Owned start.place [] trace) : Footprint start {start with machine := after.machine} trace := by
  refine ⟨?_, after.raw⟩
  intro prior row next split op inRow
  have grant : Granted start.place prior op := by
    simpa only [List.nil_append] using ownedAt owned prior row next split op inRow
  exact ⟨grant, fun _ foreign => noForeignConflict grant foreign⟩

end Snappy.FrameUncompress.RISCV64
