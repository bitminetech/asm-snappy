import SnappyProofs.UncompressBlock.RISCV64Entry

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Access Event)

def Covers (events : List Event) (address : Addr) : Prop :=
  ∃ event ∈ events, ∃ write ∈ event, write.kind = .write ∧
    ∃ byte < write.size, address = write.address + BitVec.ofNat 64 byte

def Acquired (publicByte : Addr → Prop) (earlier : List Event) (event : Event) : Prop :=
  ∀ read ∈ event, read.kind = .read →
    ∀ byte < read.size, let address := read.address + BitVec.ofNat 64 byte
      publicByte address ∨ Covers earlier address

/-- Read eligibility is updated by a whole instruction. A read can therefore
observe the bytes publicly borrowed at entry or written by an earlier retirement. -/
def OwnsEvents (publicByte : Addr → Prop) (earlier : List Event) : List Event → Prop
  | [] => True
  | event :: rest => Acquired publicByte earlier event ∧ OwnsEvents publicByte (earlier ++ [event]) rest

def BorrowedByte (p : Placement) (address : Addr) : Prop :=
  p.sourceHeader.contains address 1 ∨ p.outputHeader.contains address 1 ∨ p.source.contains address 1

theorem Covers.extend {earlier later : List Event} {address : Addr} (once : Covers earlier address) :
    Covers (earlier ++ later) address := by
  rcases once with ⟨event, seen, write, has, kind, byte, fit, atByte⟩
  exact ⟨event, List.mem_append_left _ seen, write, has, kind, byte, fit, atByte⟩

theorem Covers.prepend {earlier later : List Event} {address : Addr} (once : Covers later address) :
    Covers (earlier ++ later) address := by
  rcases once with ⟨event, seen, write, has, kind, byte, fit, atByte⟩
  exact ⟨event, List.mem_append_right _ seen, write, has, kind, byte, fit, atByte⟩

theorem OwnsEvents.append {borrowed : Addr → Prop} {past first rest : List Event}
    (left : OwnsEvents borrowed past first)
    (right : OwnsEvents borrowed (past ++ first) rest) :
    OwnsEvents borrowed past (first ++ rest) := by
  induction first generalizing past with
  | nil => simpa only [List.append_nil, List.nil_append] using right
  | cons now first ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    simpa only [List.append_assoc, List.singleton_append] using right

theorem OwnsEvents.enlarge {borrowed extra : Addr → Prop} {trace earlier front : List Event}
    (sub : ∀ address, borrowed address → extra address)
    (owned : OwnsEvents borrowed earlier trace) :
    OwnsEvents extra (front ++ earlier) trace := by
  induction trace generalizing earlier with
  | nil => trivial
  | cons event trace ih =>
    refine ⟨?_, ?_⟩
    · intro op belongs read i small
      exact (owned.1 op belongs read i small).elim (fun fresh => .inl (sub _ fresh))
        (fun before => .inr before.prepend)
    · simpa only [List.append_assoc] using ih owned.2

theorem OwnsEvents.noWritesNeeded {borrowed : Addr → Prop} {trace earlier : List Event}
    (permitted : ∀ event ∈ trace, ∀ op ∈ event, op.kind = .read →
       ∀ i < op.size, borrowed (op.address + BitVec.ofNat 64 i)) :
    OwnsEvents borrowed earlier trace := by
  induction trace generalizing earlier with
  | nil => trivial
  | cons event trace ih =>
    refine ⟨?_, ih (fun e seen => permitted e (List.mem_cons_of_mem _ seen))⟩
    intro op belongs kind i small
    exact .inl (permitted event (by simp) op belongs kind i small)

end Snappy.UncompressBlock.RISCV64
