import SnappyProofs.CompressBlock.X86_64FetchGrant

namespace Snappy.CompressBlock.X86_64

open X86

/-- Check every byte of each dynamic data access against its permitted address set. -/
def Access.dataAllowed (readable writable : Val → Prop) : Access → Prop
  | .read start width => ∀ i < width, readable (start + BitVec.ofNat 64 i)
  | .write start width => ∀ i < width, writable (start + BitVec.ofNat 64 i)
  | .fetch _ _ | .retire _ => True

def DataTrace (readable writable : Val → Prop) (trace : List Access) : Prop :=
  ∀ access ∈ trace, access.dataAllowed readable writable

theorem DataTrace.empty (readable writable : Val → Prop) : DataTrace readable writable [] := by
  simp [DataTrace]

theorem DataTrace.append {readable writable : Val → Prop} {xs ys : List Access}
    (a : DataTrace readable writable xs) (b : DataTrace readable writable ys) :
    DataTrace readable writable (xs ++ ys) :=
  fun access event => (List.mem_append.mp event).elim (a access) (b access)

theorem DataTrace.weaken {r w r' w' : Val → Prop} {xs : List Access}
    (trace : DataTrace r w xs)
    (readable : ∀ loc, r loc → r' loc) (writable : ∀ loc, w loc → w' loc) :
    DataTrace r' w' xs := by
  intro access event
  have actual := trace access event
  cases access with
  | fetch | retire => trivial
  | read _ _ => exact fun i inside => readable _ (actual i inside)
  | write _ _ => exact fun i inside => writable _ (actual i inside)

theorem DataTrace.cons {readable writable : Val → Prop} {xs : List Access} {access : Access}
    (head : access.dataAllowed readable writable) (rest : DataTrace readable writable xs) :
    DataTrace readable writable (access :: xs) := by
  intro current event
  rcases List.mem_cons.mp event with rfl | later
  · exact head
  · exact rest current later

theorem DataTrace.single {readable writable : Val → Prop} {access : Access}
    (allowed : access.dataAllowed readable writable) : DataTrace readable writable [access] :=
  .cons allowed (.empty readable writable)

theorem DataTrace.observation {readable writable : Val → Prop} {site : Site} {s t : Cpu}
    (data : DataTrace readable writable (site.dataAccesses s)) :
    DataTrace readable writable (site.observation s t) :=
  .cons trivial (data.append (.single trivial))

theorem ContainsByte.widen {base addr : Val} {size extent : Nat}
    (span : ContainsByte base size addr) (fits : size ≤ extent) : ContainsByte base extent addr := by
  obtain ⟨i, hi, equal⟩ := span
  exact ⟨i, Nat.lt_of_lt_of_le hi fits, equal⟩

theorem ContainsByte.shiftInto {base addr : Val} {start size extent : Nat}
    (part : ContainsByte (base + BitVec.ofNat 64 start) size addr)
    (fits : start + size ≤ extent) : ContainsByte base extent addr := by
  obtain ⟨i, hi, equal⟩ := part
  refine ⟨start + i, by omega, ?_⟩
  rw [equal, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

def WrittenBytes (trace : List Access) (address : Val) : Prop :=
  ∃ start width, .write start width ∈ trace ∧ ContainsByte start width address

theorem WrittenBytes.append {first last : List Access} {address : Val} :
    WrittenBytes (first ++ last) address ↔ WrittenBytes first address ∨ WrittenBytes last address := by
  constructor
  · rintro ⟨start, width, event, inside⟩
    rcases List.mem_append.mp event with head | tail
    · exact .inl ⟨start, width, head, inside⟩
    · exact .inr ⟨start, width, tail, inside⟩
  · rintro (⟨start, width, event, inside⟩ | ⟨start, width, event, inside⟩)
    · exact ⟨start, width, List.mem_append_left _ event, inside⟩
    · exact ⟨start, width, List.mem_append_right _ event, inside⟩

end Snappy.CompressBlock.X86_64
