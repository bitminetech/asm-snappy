import SnappyProofs.ReadLength.X86_64Schedule
import SnappyProofs.ReadLength.X86_64Contract
import SnappyProofs.ReadLength.X86_64Deterministic

namespace Snappy.ReadLength.X86_64
open X86

theorem offsetNat {r : Region} (valid : r.valid) {offset : Nat} (inside : offset < r.size) :
    (r.base + BitVec.ofNat 64 offset).toNat = r.base.toNat + offset := by
  have below : r.base.toNat + offset < 2 ^ 64 := by have h := valid.1; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64), Nat.mod_eq_of_lt below]

theorem containsOffset {r : Region} (valid : r.valid) {offset width : Nat}
    (fits : offset + width ≤ r.size) (positive : 0 < width) :
    r.contains (r.base + BitVec.ofNat 64 offset) width := by
  unfold Region.contains
  rw [offsetNat valid (by omega)]
  omega

theorem distinctAddresses {r q : Region} {a : Val} (different : r.disjoint q)
    (someR : r.contains a 1) (someQ : q.contains a 1) : False := by
  obtain ⟨rLo, rHi⟩ := someR
  obtain ⟨qLo, qHi⟩ := someQ
  rcases different with empty | empty | before | before <;> omega

set_option maxHeartbeats 1000000 in
private theorem siteFits : ∀ site ∈ sites, site.offset + site.bytes.length ≤ 79 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem siteNonempty : ∀ site ∈ sites, 0 < site.bytes.length := by
  decide +kernel

theorem separatedImage {s : CallState} (entry : callEntry s) :
    outputImageApart s.call.codeBase s.call.output.base := by
  intro site present i index j indexOut same
  have left : s.call.code.contains
      (s.call.codeBase + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i) 1 := by
    have region := containsOffset entry.codeValid (offset := site.offset + i) (width := 1)
      (by have fits := siteFits site present; change site.offset + i + 1 ≤ 79; omega)
      (by decide)
    simpa only [Placement.code, BitVec.ofNat_add, ← BitVec.add_assoc] using region
  have right := containsOffset entry.outputValid (offset := j) (width := 1)
    (by have h := entry.outputSize; omega) (by decide)
  exact distinctAddresses entry.separateCode (right) (same ▸ left)

theorem separatedStack {s : CallState} (entry : callEntry s) :
    returnWordApart s.call.stack.base s.call.output.base := by
  intro i iSmall j jSmall same
  have left := containsOffset entry.stackValid (offset := i) (width := 1)
    (by have h := entry.stackSize; omega) (by decide)
  have right := containsOffset entry.outputValid (offset := j) (width := 1)
    (by have h := entry.outputSize; omega) (by decide)
  exact distinctAddresses entry.separateStack right (same ▸ left)

theorem callerOutside {s : CallState} (entry : callEntry s) :
    outsideImage s.call.codeBase (s.cpu.mem.readSize .q s.call.stack.base) := by
  unfold outsideImage
  let ret := s.cpu.mem.readSize .q s.call.stack.base
  cases found : siteAt (ret - s.call.codeBase).toNat with
  | none => rfl
  | some site =>
    have member : site ∈ sites := List.mem_of_find?_eq_some found
    have offset : site.offset = (ret - s.call.codeBase).toNat := by
      have ok := List.find?_some found
      exact beq_iff_eq.mp ok
    have pc : ret = s.call.codeBase + BitVec.ofNat 64 site.offset := by
      rw [offset, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have fits := siteFits site member
    have pos := siteNonempty site member
    have within := containsOffset entry.codeValid (offset := site.offset) (width := 1)
      (by change site.offset + 1 ≤ 79; omega) (by decide)
    exfalso
    apply entry.returnOutside
    change s.call.code.contains ret 1
    rw [pc]
    exact within

theorem canonicalOffset {s : CallState} (entry : callEntry s) {offset : Nat}
    (within : offset < 79) : canonical (s.call.codeBase + BitVec.ofNat 64 offset) = true :=
  entry.codeValid.2 offset within

private theorem permittedFetch {p : Placement} (valid : p.code.valid) {offset width : Nat}
    (fits : offset + width ≤ 79) (size : 0 < width) :
    ∀ access ∈ fetchEvent p.codeBase offset width, permitted p access := by
  intro access member
  rcases List.mem_singleton.mp member with rfl
  exact containsOffset valid fits size

private theorem appendEvents {p : Placement} {a b : List (List Access)}
    (left : accessesWithin p a) (right : accessesWithin p b) :
    accessesWithin p (a ++ b) := by
  intro event belongs access member
  rcases List.mem_append.mp belongs with h | h
  · exact left _ h _ member
  · exact right _ h _ member

private theorem pureSafe {p : Placement} (valid : p.code.valid) {instructions : List (Nat × Nat)}
    (fits : ∀ i ∈ instructions, i.1 + i.2 ≤ 79 ∧ 0 < i.2) :
    accessesWithin p (pureEvents p.codeBase instructions) := by
  intro e seen
  obtain ⟨i, h, rfl⟩ := List.mem_map.mp seen
  exact permittedFetch valid (fits i h).1 (fits i h).2

private theorem withAccess {p : Placement} (valid : p.code.valid) {offset width : Nat}
    (fits : offset + width ≤ 79) (size : 0 < width)
    (extra : Access) (permittedExtra : permitted p extra) :
    ∀ a ∈ fetchEvent p.codeBase offset width ++ [extra], permitted p a := by
  intro a belongs
  rcases List.mem_append.mp belongs with observed | observed
  · exact permittedFetch valid fits size a observed
  · rcases List.mem_singleton.mp observed with rfl
    exact permittedExtra

private theorem entrySafe {s : CallState} (entry : callEntry s) :
    accessesWithin s.call (entryEvents s.call.codeBase s.call.descriptor.base) := by
  intro e belongs
  simp only [entryEvents, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl
  · apply withAccess entry.codeValid (by decide) (by decide)
    apply Or.inl
    have h := containsOffset entry.descriptorValid (offset := 0) (width := 8)
      (by have size := entry.descriptorSize; omega) (by decide)
    simpa using h
  · apply withAccess entry.codeValid (by decide) (by decide)
    exact Or.inl (containsOffset entry.descriptorValid (offset := 8) (width := 8)
      (by have size := entry.descriptorSize; omega) (by decide))
  all_goals exact permittedFetch entry.codeValid (by decide) (by decide)

private theorem groupSafe {s : CallState} (entry : callEntry s) (offset shift : Nat)
    (byte : Option UInt8) (within : byte.isSome → offset + 1 ≤ s.call.input.size) :
    accessesWithin s.call (groupEvents s.call.codeBase s.call.input.base offset shift byte) := by
  refine appendEvents (pureSafe entry.codeValid (by decide +kernel)) ?_
  cases byte with
  | none => simp [accessesWithin]
  | some byte =>
    apply appendEvents (a := [_])
    · intro e belongs
      rcases List.mem_singleton.mp belongs with rfl
      apply withAccess entry.codeValid (by decide) (by decide)
      exact Or.inr (Or.inl (containsOffset entry.inputValid (width := 1) (within rfl) (by decide)))
    change accessesWithin s.call
      ((pureEvents s.call.codeBase [(25, 3), (28, 3), (31, 2)] ++
        (if shift = 28 then pureEvents s.call.codeBase [(33, 3), (36, 2)] else [])) ++
        (if shift = 28 ∧ 16 ≤ byte.toNat then [] else
          pureEvents s.call.codeBase [(38, 3), (41, 4), (45, 3), (48, 3), (51, 5), (56, 2)] ++
          if byte.toNat < 128 then [] else pureEvents s.call.codeBase [(58, 3), (61, 2)]))
    apply appendEvents
    · apply appendEvents
      · exact pureSafe entry.codeValid (by decide +kernel)
      · split
        · exact pureSafe entry.codeValid (by decide +kernel)
        · simp [accessesWithin]
    · split
      · simp [accessesWithin]
      · apply appendEvents
        · exact pureSafe entry.codeValid (by decide +kernel)
        · split
          · simp [accessesWithin]
          · exact pureSafe entry.codeValid (by decide +kernel)

private theorem loopSafe {s : CallState} (entry : callEntry s) (fuel offset : Nat)
    (bytes : List UInt8) (within : offset + bytes.length ≤ s.call.input.size) :
    accessesWithin s.call (loopEvents s.call.codeBase s.call.input.base fuel offset bytes) := by
  induction fuel generalizing offset bytes with
  | zero => simp [loopEvents, accessesWithin]
  | succ fuel ih =>
    cases bytes with
    | nil => exact groupSafe entry offset (7 * offset) none (by simp)
    | cons byte tail =>
      refine appendEvents (groupSafe entry offset (7 * offset) (some byte)
        (by simp at within; omega)) ?_
      split
      · simp [accessesWithin]
      split
      · simp [accessesWithin]
      · exact ih (offset + 1) tail (by simp at within; omega)

private theorem epilogueSafe {s : CallState} (entry : callEntry s) (ok : Bool) :
    accessesWithin s.call (epilogueEvents s.call.codeBase s.call.output.base s.call.stack.base ok) := by
  have stackWord : s.call.stack.contains s.call.stack.base 8 := by
    have h := containsOffset entry.stackValid (offset := 0) (width := 8)
      (by have size := entry.stackSize; omega) (by decide)
    simpa using h
  cases ok <;> intro e belongs
  · simp only [epilogueEvents, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil,
      or_false] at belongs
    rcases belongs with rfl | rfl
    · exact permittedFetch entry.codeValid (by decide) (by decide)
    · exact withAccess entry.codeValid (by decide) (by decide) _ (Or.inr (Or.inr stackWord))
  · simp only [epilogueEvents, ite_true, List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with rfl | rfl | rfl | rfl
    · apply withAccess entry.codeValid (by decide) (by decide)
      have h := containsOffset entry.outputValid (offset := 0) (width := 8)
        (by have size := entry.outputSize; omega) (by decide)
      simpa [permitted] using h
    · exact withAccess entry.codeValid (by decide) (by decide) _
        (containsOffset entry.outputValid (offset := 8) (width := 8)
          (by have size := entry.outputSize; omega) (by decide))
    · exact permittedFetch entry.codeValid (by decide) (by decide)
    · exact withAccess entry.codeValid (by decide) (by decide) _ (Or.inr (Or.inr stackWord))

def expectedTrace (s : CallState) : List (List Access) :=
  invocationEvents s.call.codeBase s.call.descriptor.base s.call.input.base
    s.call.output.base s.call.stack.base s.call.bytes

theorem traceSafe {s : CallState} (entry : callEntry s) :
    accessesWithin s.call (expectedTrace s) :=
  appendEvents (appendEvents (entrySafe entry) (loopSafe entry 5 0 s.call.bytes
    (by simpa using entry.inputSize))) (epilogueSafe entry _)

end Snappy.ReadLength.X86_64
