import SnappyProofs.FrameCompress.X86_64RegisterOps

namespace Snappy.FrameCompress.X86_64

open X86

def varintGroup (remaining : Val) : UInt8 :=
  UInt8.ofNat (if remaining.toNat < 128 then remaining else remaining ||| 128#64).toNat

theorem varintGroup_natural (remaining : Val) :
    varintGroup remaining = UInt8.ofNat
      (if remaining.toNat < 128 then remaining.toNat else remaining.toNat % 128 + 128) := by
  by_cases last : remaining.toNat < 128
  · simp [varintGroup, last]
  · simp only [varintGroup, last, ite_false]
    have digit : BitVec.ofNat 8 (remaining.toNat % 128 + 128) =
        (remaining.setWidth 7).zeroExtend 8 + 128#8 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth]
    have append : (1#1) ++ (remaining.setWidth 7) =
        (remaining.setWidth 7).zeroExtend 8 + 128#8 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_add]
      change 128 + (remaining.setWidth 7).toNat =
        (((remaining.setWidth 7).setWidth 8).toNat + 128) % 256
      have low := (remaining.setWidth 7).isLt
      have widened : ((remaining.setWidth 7).setWidth 8).toNat = (remaining.setWidth 7).toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : (remaining.setWidth 7).toNat < 2 ^ 8)]
      rw [widened]
      omega
    have taken : (remaining ||| 128#64).setWidth 8 =
        (remaining.setWidth 7).zeroExtend 8 + 128#8 := by
      rw [← append]
      apply BitVec.eq_of_getLsbD_eq
      intro j fits
      have choices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or]
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp <;> first | rfl | (cases remaining.getLsbD _ <;> rfl)
    apply UInt8.toBitVec_inj.mp
    change BitVec.ofNat 8 (remaining ||| 128#64).toNat = BitVec.ofNat 8 _
    rw [digit]
    exact taken


end Snappy.FrameCompress.X86_64
