import SnappyProofs.ReadLength.ARM64Contract
namespace Snappy.ReadLength.ARM64
open Arm64 SnappyProofs
theorem containsOffset {r : Region} {i width : Nat} (valid : r.valid)
    (fits : i + width ≤ r.size) (widthPositive : 0 < width) :
    r.contains ⟨r.base + BitVec.ofNat 64 i, width⟩ := by
  have small : r.base.toNat + i < 2 ^ 64 := by unfold Region.valid at valid; omega
  have natural : (r.base + BitVec.ofNat 64 i).toNat = r.base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt small]
  simp only [Region.contains, natural]
  omega

private theorem siteSafe (p : Placement) (stack : Addr) (i : Nat) (reads writes : List Access)
    (code : p.code.valid) (index : i < 24)
    (read : ∀ r ∈ reads, p.span.contains r ∨ p.input.contains r)
    (write : ∀ w ∈ writes, p.output.contains w) :
    accessesWithin p [site p.codeBase i stack reads writes] := by
  intro event member
  rcases List.mem_singleton.mp member with rfl
  exact ⟨containsOffset code (by change 4 * i + 4 ≤ 96; omega) (by decide), read, write⟩

private theorem sitesSafe (p : Placement) (stack : Addr) (indices : List Nat)
    (code : p.code.valid) (small : ∀ i ∈ indices, i < 24) :
    accessesWithin p (sites p.codeBase stack indices) := by
  intro event member
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  exact siteSafe p stack i [] [] code (small i hi) (by simp) (by simp) _ (by simp)

private theorem accessAppend {p : Placement} {a b : List Event}
    (left : accessesWithin p a) (right : accessesWithin p b) :
    accessesWithin p (a ++ b) := by
  intro e member
  rcases List.mem_append.mp member with h | h
  · exact left e h
  · exact right e h

private theorem pairWithin {r : Region} (valid : r.valid) (capacity : 16 ≤ r.size) :
    ∀ a ∈ pairAccess r.base, r.contains a := by
  intro a h
  simp only [pairAccess, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · have item := containsOffset (i := 0) (width := 8) valid (by omega) (by decide)
    simpa using item
  · exact containsOffset (i := 8) (width := 8) valid (by omega) (by decide)

private theorem prologueSafe {p : Placement} {sp : Addr} (code : p.code.valid)
    (span : p.span.valid) (spanSize : 16 ≤ p.span.size) :
    accessesWithin p (prologue p.codeBase sp p.span.base) := by
  apply accessAppend (a := [site p.codeBase 0 sp (pairAccess p.span.base)])
  · exact siteSafe p sp 0 (pairAccess p.span.base) [] code (by decide)
      (fun a h => Or.inl (pairWithin span spanSize a h)) (by simp)
  · apply sitesSafe p sp [1, 2, 3] code
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl) <;> decide

private theorem epilogueSafe {p : Placement} {sp : Addr} (code : p.code.valid)
    (output : p.output.valid) (outputSize : 16 ≤ p.output.size) (ok : Bool) :
    accessesWithin p (epilogue p.codeBase sp p.output.base ok) := by
  cases ok
  · apply sitesSafe p sp [22, 23] code
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl) <;> decide
  · apply accessAppend (a := [site p.codeBase 19 sp [] (pairAccess p.output.base)])
    · exact siteSafe p sp 19 [] (pairAccess p.output.base) code (by decide) (by simp)
        (pairWithin output outputSize)
    · apply sitesSafe p sp [20, 21] code
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro i (rfl | rfl) <;> decide

private theorem groupSafe {p : Placement} {sp : Addr} (offset shift : Nat)
    (code : p.code.valid) (input : p.input.valid) (b : Option UInt8)
    (within : b.isSome → offset + 1 ≤ p.input.size) :
    accessesWithin p (groupSchedule p.codeBase sp p.input.base offset shift b) := by
  apply accessAppend (a := sites p.codeBase sp [4, 5])
  · apply sitesSafe p sp [4, 5] code
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl) <;> decide
  · cases b with
    | none => simp [accessesWithin]
    | some byte =>
      apply accessAppend (a := [site p.codeBase 6 sp [⟨p.input.base + BitVec.ofNat 64 offset, 1⟩]])
      · apply siteSafe p sp 6 [⟨p.input.base + BitVec.ofNat 64 offset, 1⟩] [] code (by decide)
        · intro a h
          rcases List.mem_singleton.mp h with rfl
          exact Or.inr (containsOffset input (within rfl) (by decide))
        · simp
      · apply accessAppend
        · split
          · apply sitesSafe _ _ _ code
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro i (rfl | rfl | rfl | rfl | rfl) <;> decide
          · apply sitesSafe _ _ _ code
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro i (rfl | rfl | rfl) <;> decide
        · split
          · simp [accessesWithin]
          · apply accessAppend
            · apply sitesSafe _ _ _ code
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro i (rfl | rfl | rfl | rfl | rfl) <;> decide
            · split
              · simp [accessesWithin]
              · apply sitesSafe _ _ _ code
                simp only [List.mem_cons, List.not_mem_nil, or_false]
                rintro i (rfl | rfl) <;> decide

private theorem loopSafe {p : Placement} {sp : Addr} (fuel offset : Nat)
    (remaining : List UInt8) (code : p.code.valid) (input : p.input.valid)
    (within : offset + remaining.length ≤ p.input.size) :
    accessesWithin p (loopSchedule p.codeBase sp p.input.base fuel offset remaining) := by
  induction fuel generalizing offset remaining with
  | zero => simp [loopSchedule, accessesWithin]
  | succ fuel ih =>
    cases remaining with
    | nil => exact groupSafe offset (7 * offset) code input none (by simp)
    | cons byte rest =>
      refine accessAppend (groupSafe offset (7 * offset) code input (some byte) (by simp at within; omega)) ?_
      split
      · simp [accessesWithin]
      · exact ih (offset + 1) rest (by simp at within; omega)

private theorem groupBound (base stack source : Addr) (offset shift : Nat) (b : Option UInt8) :
    (groupSchedule base stack source offset shift b).length ≤ 15 := by
  cases b with
  | none => simp [groupSchedule, sites]
  | some byte =>
    simp only [groupSchedule, List.length_append, sites, List.length_map]
    split <;> split <;> (try split) <;> simp

private theorem loopBound (base stack source : Addr) (fuel offset : Nat) (remaining : List UInt8) :
    (loopSchedule base stack source fuel offset remaining).length ≤ 15 * fuel := by
  induction fuel generalizing offset remaining with
  | zero => exact Nat.le_refl 0
  | succ fuel ih =>
    cases remaining with
    | nil => exact Nat.le_trans (groupBound _ _ _ _ _ _) (by omega)
    | cons byte rest =>
      have group := groupBound base stack source offset (7 * offset) (some byte)
      have tail := ih (offset + 1) rest
      simp only [loopSchedule, List.length_append]
      split
      · simp only [List.length_nil, Nat.add_zero]
        omega
      · rw [Nat.mul_succ]
        omega

theorem expectedSafe {s : CallState} (entry : callEntry s) :
    accessesWithin s.call (expectedTrace s) := by
  obtain ⟨code, span, input, output, spanSize, inputSize, outputSize, _⟩ := entry
  exact accessAppend
    (accessAppend (prologueSafe code span spanSize) (loopSafe 5 0 s.call.bytes code input (by simpa using inputSize)))
    (epilogueSafe code output outputSize _)

theorem expectedBound (s : CallState) : (expectedTrace s).length ≤ 82 := by
  have loop := loopBound s.call.codeBase s.cpu.sp s.call.input.base 5 0 s.call.bytes
  have tail : (epilogue s.call.codeBase s.cpu.sp s.call.output.base
      (SnappyReference.readLength s.call.bytes).isSome).length ≤ 3 := by
    cases h : (SnappyReference.readLength s.call.bytes).isSome <;> simp [epilogue, sites]
  unfold expectedTrace
  rw [List.length_append, List.length_append]
  change 4 + _ + _ ≤ 82
  omega

end Snappy.ReadLength.ARM64
