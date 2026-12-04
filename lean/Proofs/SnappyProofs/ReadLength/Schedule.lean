import Init.Data.UInt.Lemmas
import Init.Omega
import Init.Data.BitVec.Bitblast

namespace Snappy.ReadLength

/-- The loop's successive unsigned comparisons allow reading at most five
bytes. A last byte of 16 or greater is rejected before writing the result.
The suffix is retained so the consumed count can be compared without a
second traversal of the header. -/
def scan : Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, value, byte :: rest =>
    if fuel = 0 ∧ 16 ≤ byte.toNat then none
    else
      let next := value + (byte.toNat % 128) * 2 ^ (7 * (4 - fuel))
      if byte.toNat < 128 then some (next, rest) else scan fuel next rest

def readCount : Nat → List UInt8 → Nat
  | 0, _ | _, [] => 0
  | fuel + 1, byte :: rest =>
    if (fuel = 0 ∧ 16 ≤ byte.toNat) ∨ byte.toNat < 128 then 1
    else 1 + readCount fuel rest

theorem readCount_bounds (fuel : Nat) (input : List UInt8) :
    readCount fuel input ≤ fuel ∧ readCount fuel input ≤ input.length := by
  induction fuel generalizing input with
  | zero => simp [readCount]
  | succ fuel ih =>
    cases input with
    | nil => simp [readCount]
    | cons byte rest =>
      specialize ih rest
      simp only [readCount, List.length_cons]
      split <;> omega

theorem scan_some_suffix {fuel value : Nat} {input : List UInt8} {n : Nat}
    {remaining : List UInt8} (result : scan fuel value input = some (n, remaining)) :
    remaining = input.drop (readCount fuel input) ∧ 0 < readCount fuel input := by
  induction fuel generalizing value input with
  | zero => simp [scan] at result
  | succ fuel ih =>
    cases input with
    | nil => simp [scan] at result
    | cons byte rest =>
      simp only [scan, readCount] at result ⊢
      split at result
      next bad => simp at result
      next good =>
        split at result
        next last =>
          have eq : remaining = rest := (congrArg Prod.snd (Option.some.inj result)).symm
          simp [last, eq]
        next more =>
          have smaller := ih result
          simp [good, more, smaller.1, Nat.add_comm 1, List.drop_succ_cons]

theorem scan_value_fit {fuel value : Nat} {input : List UInt8} {n : Nat}
    {remaining : List UInt8} (fuelBound : fuel ≤ 5)
    (valueBound : value < 2 ^ (7 * (5 - fuel)))
    (result : scan fuel value input = some (n, remaining)) : n < 2 ^ 32 := by
  induction fuel generalizing value input with
  | zero => simp [scan] at result
  | succ fuel ih =>
    have same : 5 - (fuel + 1) = 4 - fuel := by omega
    rw [same] at valueBound
    cases input with
    | nil => simp [scan] at result
    | cons byte rest =>
      have digit : byte.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
      simp only [scan] at result
      split at result
      next bad => simp at result
      next good =>
        split at result
        next last =>
          have eq := congrArg Prod.fst (Option.some.inj result)
          simp at eq
          subst n
          rcases (show fuel = 0 ∨ fuel = 1 ∨ fuel = 2 ∨ fuel = 3 ∨ fuel = 4 by omega) with
            rfl | rfl | rfl | rfl | rfl <;> simp at valueBound good ⊢
          · have small : byte.toNat % 128 = byte.toNat := Nat.mod_eq_of_lt (by omega)
            rw [small]
            omega
          all_goals omega
        next more =>
          apply ih (by omega) _ result
          rcases (show fuel = 0 ∨ fuel = 1 ∨ fuel = 2 ∨ fuel = 3 ∨ fuel = 4 by omega) with
            rfl | rfl | rfl | rfl | rfl <;> simp at valueBound ⊢ <;> omega

/-- A successful result consists of a 32-bit length and the exact number
of inspected bytes within the supplied span. -/
theorem scan_invariants {input : List UInt8} {n : Nat} {remaining : List UInt8}
    (result : scan 5 0 input = some (n, remaining)) :
    n < 2 ^ 32 ∧ 1 ≤ input.length - remaining.length ∧
    input.length - remaining.length ≤ 5 ∧
    input.length - remaining.length ≤ input.length := by
  obtain ⟨eq, positive⟩ := scan_some_suffix result
  obtain ⟨limit, extent⟩ := readCount_bounds 5 input
  rw [eq, List.length_drop]
  exact ⟨scan_value_fit (by decide) (by decide) result, by omega, by omega, by omega⟩

/-- The low bits already accumulated and the shifted new group are disjoint. -/
theorem combine_eq_add (acc byte : BitVec 64) (shift : Nat)
    (low : acc.toNat < 2 ^ shift) :
    acc ||| ((byte &&& 0x7f#64) <<< shift) =
      acc + ((byte &&& 0x7f#64) <<< shift) := by
  symm
  apply BitVec.add_eq_or_of_and_eq_zero
  apply BitVec.eq_of_getLsbD_eq
  intro i
  by_cases before : i < shift
  · simp [before]
  · have small : acc.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by omega))
    have absent : acc.getLsbD i = false := Nat.testBit_lt_two_pow small
    simp [absent]


/-- Through the fifth group the machine accumulator agrees with the
natural-number expression in the reference. -/
theorem combine_value (acc byte : BitVec 64) (group : Nat) (bound : group ≤ 4)
    (low : acc.toNat < 2 ^ (7 * group)) :
    (acc ||| ((byte &&& 0x7f#64) <<< (7 * group))).toNat =
      acc.toNat + (byte.toNat % 128) * 2 ^ (7 * group) := by
  rw [combine_eq_add acc byte (7 * group) low]
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_and]
  change (acc.toNat + ((byte.toNat &&& 127) * 2 ^ (7 * group)) % 2 ^ 64) % 2 ^ 64 = _
  rw [show (127 : Nat) = 2 ^ 7 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mod_mod]
  apply Nat.mod_eq_of_lt
  have digit : byte.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
  rcases (show group = 0 ∨ group = 1 ∨ group = 2 ∨ group = 3 ∨ group = 4 by omega)
    with rfl | rfl | rfl | rfl | rfl <;> simp at low ⊢ <;> omega

end Snappy.ReadLength
