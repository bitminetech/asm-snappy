import SnappyProofs.ReadLength.RISCV64Fetched

noncomputable section

namespace Snappy.ReadLength.RISCV64
open SnappyProofs.RISCV64Scalar

def permitted (p : Placement) (access : Access) : Prop :=
  match access.kind with
  | .fetch => p.executable.contains access.address access.size
  | .read => p.descriptor.contains access.address access.size ∨
    p.input.contains access.address access.size
  | .write => p.output.contains access.address access.size

def accessesWithin (p : Placement) (trace : List Event) : Prop :=
  ∀ e ∈ trace, ∀ a ∈ e, permitted p a

theorem containsOffset {r : Region} (valid : r.valid) {offset width : Nat}
    (fits : offset + width ≤ r.size) (positive : 0 < width) :
    r.contains (r.base + BitVec.ofNat 64 offset) width := by
  have below : r.base.toNat + offset < 2 ^ 64 := by unfold Region.valid at valid; omega
  unfold Region.contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
    Nat.mod_eq_of_lt below]
  omega

theorem fetchExtent {p : Placement} (valid : p.executable.valid) {offset width : Nat}
    (fits : offset + width ≤ 74) (notTiny : 2 ≤ width) :
    ∀ a ∈ instructionFetch (p.codeBase + BitVec.ofNat 64 offset) width, permitted p a := by
  unfold instructionFetch
  split
  · intro a picked
    rcases List.mem_singleton.mp picked with rfl
    exact containsOffset valid (width := 4) (by change offset + 4 ≤ 76; omega) (by decide)
  · split
    · intro a picked
      rcases List.mem_singleton.mp picked with rfl
      exact containsOffset valid (width := 2) (by change offset + 2 ≤ 76; omega) (by decide)
    · intro a picked
      simp only [List.mem_cons, List.not_mem_nil, or_false] at picked
      rcases picked with rfl | rfl
      · exact containsOffset valid (width := 2) (by change offset + 2 ≤ 76; omega) (by decide)
      · have bound := containsOffset valid (offset := offset + 2) (width := 2)
          (by change offset + 2 + 2 ≤ 76; omega) (by decide)
        simpa only [permitted, Placement.executable, BitVec.ofNat_add, ← BitVec.add_assoc] using bound

private theorem siteSafe {p : Placement} (valid : p.executable.valid) {offset width : Nat}
    (fits : offset + width ≤ 74) (notTiny : 2 ≤ width) {data : List Access}
    (allowed : ∀ a ∈ data, permitted p a) :
    ∀ a ∈ site p.codeBase offset width data, permitted p a := by
  intro a member
  rcases List.mem_append.mp member with h | h
  · exact fetchExtent valid fits notTiny a h
  · exact allowed a h

private theorem traceAppend {p : Placement} {a b : List Event}
    (first : accessesWithin p a) (rest : accessesWithin p b) :
    accessesWithin p (a ++ b) := by
  intro e member a h
  rcases List.mem_append.mp member with left | right
  · exact first e left a h
  · exact rest e right a h

private theorem sitesSafe {p : Placement} (valid : p.executable.valid) {entries : List (Nat × Nat)}
    (fits : ∀ slot ∈ entries, slot.1 + slot.2 ≤ 74 ∧ 2 ≤ slot.2) :
    accessesWithin p (sites p.codeBase entries) := by
  intro e member
  obtain ⟨⟨offset, width⟩, atSlot, rfl⟩ := List.mem_map.mp member
  exact siteSafe valid (fits _ atSlot).1 (fits _ atSlot).2 (by simp)

private theorem descriptorSafe {s : CallState} (entry : Entry s) :
    accessesWithin s.call (prologue s.call.codeBase s.call.descriptor.base) := by
  have zero : s.call.descriptor.contains s.call.descriptor.base 8 := by
    have allowed := containsOffset entry.descriptorValid (offset := 0) (width := 8)
      (by have size := entry.descriptorSize; omega) (by decide)
    simpa using allowed
  have eight : s.call.descriptor.contains (s.call.descriptor.base + 8#64) 8 :=
    containsOffset entry.descriptorValid (offset := 8) (width := 8)
      (by have size := entry.descriptorSize; omega) (by decide)
  intro e member
  simp only [prologue, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · apply siteSafe entry.codeValid (by decide) (by decide)
    rintro _ a
    rcases List.mem_singleton.mp a with rfl
    exact Or.inl zero
  · apply siteSafe entry.codeValid (by decide) (by decide)
    rintro _ a
    rcases List.mem_singleton.mp a with rfl
    exact Or.inl eight
  all_goals exact siteSafe entry.codeValid (by decide) (by decide) (by simp)

private theorem groupSafe {s : CallState} (entry : Entry s) (offset : Nat) (last : Bool)
    (byte : Option UInt8) (valid : byte.isSome → offset + 1 ≤ s.call.input.size) :
    accessesWithin s.call (loopGroup s.call.codeBase s.call.input.base offset last byte) := by
  apply traceAppend (a := [site s.call.codeBase 10 4])
  · intro e h
    rcases List.mem_singleton.mp h with rfl
    exact siteSafe entry.codeValid (by decide) (by decide) (by simp)
  cases byte with
  | none => simp [accessesWithin]
  | some b =>
    let reads : List Event :=
      [site s.call.codeBase 14 4, site s.call.codeBase 18 4
        [⟨.read, s.call.input.base + BitVec.ofNat 64 offset, 1⟩]]
    let pureSteps := sites s.call.codeBase [(22, 2), (24, 2), (26, 4)]
    let optional := if last then sites s.call.codeBase [(30, 2), (32, 4)] else []
    let continuation :=
      if last = true ∧ 16 ≤ b.toNat then [] else
        sites s.call.codeBase [(36, 4), (40, 4), (44, 4), (48, 4), (52, 4)] ++
        if b.toNat < 128 then [] else sites s.call.codeBase [(56, 2), (58, 2)]
    change accessesWithin s.call (reads ++ pureSteps ++ optional ++ continuation)
    refine traceAppend (traceAppend (traceAppend ?_ ?_) ?_) ?_
    · intro e h
      simp only [reads, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact siteSafe entry.codeValid (by decide) (by decide) (by simp)
      · apply siteSafe entry.codeValid (by decide) (by decide)
        rintro _ h
        rcases List.mem_singleton.mp h with rfl
        exact Or.inr (containsOffset entry.inputValid (width := 1) (valid rfl) (by decide))
    · exact sitesSafe entry.codeValid (by decide +kernel)
    · unfold optional
      split
      · exact sitesSafe entry.codeValid (by decide +kernel)
      · simp [accessesWithin]
    · unfold continuation
      split
      · simp [accessesWithin]
      · apply traceAppend
        · exact sitesSafe entry.codeValid (by decide +kernel)
        · split
          · simp [accessesWithin]
          · exact sitesSafe entry.codeValid (by decide +kernel)

private theorem loopSafe {s : CallState} (entry : Entry s) (fuel offset : Nat) (bytes : List UInt8)
    (within : offset + bytes.length ≤ s.call.input.size) :
    accessesWithin s.call (loopSchedule s.call.codeBase s.call.input.base fuel offset bytes) := by
  induction fuel generalizing offset bytes with
  | zero => simp [loopSchedule, accessesWithin]
  | succ fuel ih =>
    cases bytes with
    | nil => exact groupSafe entry offset _ none (by simp)
    | cons byte rest =>
      refine traceAppend (groupSafe entry offset _ (some byte) (by simp at within; omega)) ?_
      split
      · simp [accessesWithin]
      · split
        · simp [accessesWithin]
        · exact ih (offset + 1) rest (by simp at within; omega)

private theorem epilogueSafe {s : CallState} (entry : Entry s) (ok : Bool) :
    accessesWithin s.call (epilogue s.call.codeBase s.call.output.base ok) := by
  cases ok <;> intro e member
  · simp only [epilogue, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl <;>
      exact siteSafe entry.codeValid (by decide) (by decide) (by simp)
  · simp only [epilogue, ite_true, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · apply siteSafe entry.codeValid (by decide) (by decide)
      intro w selected
      rcases List.mem_singleton.mp selected with rfl
      have allowed := containsOffset entry.outputValid (offset := 0) (width := 8)
        (by have size := entry.outputSize; omega) (by decide)
      simpa [permitted] using allowed
    · apply siteSafe entry.codeValid (by decide) (by decide)
      intro w selected
      rcases List.mem_singleton.mp selected with rfl
      exact containsOffset entry.outputValid (offset := 8) (width := 8)
        (by have size := entry.outputSize; omega) (by decide)
    all_goals exact siteSafe entry.codeValid (by decide) (by decide) (by simp)

def invocationTrace (s : CallState) : List Event :=
  expectedTrace s.call.codeBase s.call.descriptor.base s.call.input.base s.call.output.base s.call.bytes

theorem invocationTrace_safe {s : CallState} (entry : Entry s) :
    accessesWithin s.call (invocationTrace s) :=
  traceAppend (traceAppend (descriptorSafe entry) (loopSafe entry 5 0 s.call.bytes
    (by simpa using entry.inputSize))) (epilogueSafe entry _)

private theorem loopGroupBound (base source : Addr) (offset : Nat) (last : Bool) (byte : Option UInt8) :
    (loopGroup base source offset last byte).length ≤ 15 := by
  cases byte with
  | none => simp [loopGroup]
  | some byte =>
    simp only [loopGroup, List.length_cons, List.length_append, sites, List.length_map]
    split <;> split <;> (try split) <;> simp

private theorem loopBound (base source : Addr) (fuel offset : Nat) (bytes : List UInt8) :
    (loopSchedule base source fuel offset bytes).length ≤ 15 * fuel := by
  induction fuel generalizing offset bytes with
  | zero => simp [loopSchedule]
  | succ fuel ih =>
    cases bytes with
    | nil =>
      change (loopGroup base source offset (fuel == 0) none).length ≤ 15 * (fuel + 1)
      have count := loopGroupBound base source offset (fuel == 0) none
      omega
    | cons byte rest =>
      have initial := loopGroupBound base source offset (fuel == 0) (some byte)
      have more := ih (offset + 1) rest
      rw [loopSchedule, List.length_append]
      split
      · simp only [List.length_nil]; omega
      · split
        · simp only [List.length_nil]; omega
        · omega

theorem invocationTrace_bound (s : CallState) : (invocationTrace s).length ≤ 84 := by
  have loops := loopBound s.call.codeBase s.call.input.base 5 0 s.call.bytes
  have last : (epilogue s.call.codeBase s.call.output.base
    (SnappyReference.readLength s.call.bytes).isSome).length ≤ 4 := by
    unfold epilogue
    split <;> simp
  unfold invocationTrace expectedTrace
  simp only [List.length_append]
  have entries : (prologue s.call.codeBase s.call.descriptor.base).length = 5 := rfl
  rw [entries]
  omega

end Snappy.ReadLength.RISCV64
