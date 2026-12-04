import Init.Data.BitVec.Lemmas
import Init.Omega

namespace Snappy.FrameCompressSize

/-- The specified upper bound including the ByteList header, stream identifier
and per-chunk metadata. -/
def requiredBytes (count : Nat) : Nat :=
  24 + 10 + count + 8 * ((count + 65535) / 65536)

/-- Field constraints of a ByteList header. A readable header alone supplies
no corresponding accessible extent for the payload. -/
def HeaderFieldsValid (size offset count : BitVec 64) : Prop :=
  24 ≤ offset.toNat ∧ offset.toNat % 8 = 0 ∧
    offset.toNat + count.toNat ≤ size.toNat

/-- Carry, as tested by x86-64 with JC and ARM64 with B.CS. -/
def carry (left right : BitVec 64) : Bool :=
  left.uaddOverflow right

/-- The arithmetic and guards shared by the three instruction sequences.
The result `none` represents refusal before the output store. -/
def checkedWords (overflow : BitVec 64 → BitVec 64 → Bool) (count : BitVec 64) :
    Option (BitVec 64) :=
  if overflow count 65535 then none
  else
    let chunks := (count + 65535) >>> 16
    let overhead := (chunks <<< 3) + 34
    if overflow count overhead then none else some (count + overhead)

theorem requiredBytes_monotone {left right : Nat} (h : left ≤ right) :
    requiredBytes left ≤ requiredBytes right := by
  unfold requiredBytes
  have chunks := Nat.div_le_div_right (Nat.add_le_add_right h 65535) (c := 65536)
  omega

/-- Exact admission threshold for the u64 output. -/
theorem requiredBytes_fits (count : Nat) :
    requiredBytes count < 2 ^ 64 ↔ count ≤ 0xfff8003ffe000fd5 := by
  constructor
  · intro fits
    by_cases small : count ≤ 0xfff8003ffe000fd5
    · exact small
    · have lower := requiredBytes_monotone (show 0xfff8003ffe000fd6 ≤ count by omega)
      have overflow : requiredBytes 0xfff8003ffe000fd6 = 2 ^ 64 := by decide +kernel
      omega
  · intro small
    have upper := requiredBytes_monotone small
    have limit : requiredBytes 0xfff8003ffe000fd5 = 2 ^ 64 - 1 := by decide +kernel
    omega

/-- RISC-V tests carry with a BLTU comparing the sum with its left operand. -/
theorem sum_less_iff_carry (left right : BitVec 64) :
    ((left + right).ult left) = carry left right := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ult_iff_toNat_lt, carry, BitVec.uaddOverflow, decide_eq_true_eq,
    BitVec.toNat_add, ge_iff_le]
  have leftBound := left.isLt
  have rightBound := right.isLt
  omega

set_option maxRecDepth 4096 in
/-- Both approaches return exactly the sizes representable in u64. This is
an arithmetic result. Instruction decoding, execution and memory effects
must be discharged separately for each ISA and artifact. -/
theorem checkedWords_correct (count : BitVec 64) :
    (checkedWords carry count).map BitVec.toNat =
      if requiredBytes count.toNat < 2 ^ 64 then some (requiredBytes count.toNat) else none := by
  have fits := requiredBytes_fits count.toNat
  have countLimit := count.isLt
  have roundBits : (65535 : BitVec 64).toNat = 65535 := rfl
  have headerBits : (34 : BitVec 64).toNat = 34 := rfl
  unfold checkedWords
  simp only [carry, BitVec.uaddOverflow, decide_eq_true_eq, ge_iff_le, roundBits]
  split
  next roundedOverflow =>
    have tooLarge : ¬ requiredBytes count.toNat < 2 ^ 64 := fun ok => by
      have threshold := fits.mp ok
      omega
    simp [tooLarge]
  next roundedFits =>
    have overheadNat :
        ((((count + (65535 : BitVec 64)) >>> 16) <<< 3) + 34).toNat =
          8 * ((count.toNat + 65535) / 65536) + 34 := by
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
        Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow, roundBits, headerBits]
      rw [Nat.mod_eq_of_lt (show count.toNat + 65535 < 2 ^ 64 by omega)]
      rw [Nat.mod_eq_of_lt (show (count.toNat + 65535) / 65536 * 8 < 2 ^ 64 by omega)]
      rw [Nat.mod_eq_of_lt (show (count.toNat + 65535) / 65536 * 8 + 34 < 2 ^ 64 by omega)]
      omega
    rw [overheadNat]
    simp only [requiredBytes]
    split
    next outputOverflow =>
      have tooLarge : ¬ 24 + 10 + count.toNat + 8 * ((count.toNat + 65535) / 65536) < 2 ^ 64 := by
        omega
      simp [tooLarge]
    next outputFits =>
      have ok : 24 + 10 + count.toNat + 8 * ((count.toNat + 65535) / 65536) < 2 ^ 64 := by
        omega
      simp only [ok, ite_true, Option.map_some, BitVec.toNat_add, overheadNat]
      rw [Nat.mod_eq_of_lt (show count.toNat + (8 * ((count.toNat + 65535) / 65536) + 34) < 2 ^ 64 by omega)]
      congr 1
      omega

theorem checkedWords_bltu_correct (count : BitVec 64) :
    (checkedWords (fun left right => (left + right).ult left) count).map BitVec.toNat =
      if requiredBytes count.toNat < 2 ^ 64 then some (requiredBytes count.toNat) else none := by
  simp only [sum_less_iff_carry]
  exact checkedWords_correct count

/-- A header that agrees with the field constraints but requires refusal. -/
theorem oversized_header :
    HeaderFieldsValid 0xfffffffffffffff8 24 0xffffffffffffffe0 ∧
    requiredBytes (0xffffffffffffffe0#64).toNat = 18448995873523236866 ∧
    checkedWords carry 0xffffffffffffffe0 = none := by
  unfold HeaderFieldsValid
  decide +kernel

end Snappy.FrameCompressSize
