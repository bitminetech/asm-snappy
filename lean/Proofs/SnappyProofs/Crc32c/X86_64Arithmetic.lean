import X86.Semantics
import SnappyProofs.Crc32c.Digest

namespace Snappy.Crc32c.X86_64

open X86

theorem truncated (width : Size) (word : Val) :
    Value.trunc width word = (word.setWidth width.bits).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i within
  simp only [Value.trunc_getLsbD, BitVec.getLsbD_setWidth, decide_eq_true within, Bool.true_and]
  exact Bool.and_comm _ _

theorem compare_carry (left right : Val) (flags : Flags) :
    Cc.ae.eval (Flags.sub .q left right flags) = decide (right.toNat ≤ left.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subCF, Value.uval, Value.trunc_q]
  by_cases less : left.toNat < right.toNat
  · simp [less, show ¬right.toNat ≤ left.toNat by omega]
  · simp [less, show right.toNat ≤ left.toNat by omega]

theorem rotate_word (word : Val) (carry : Bool) :
    Flags.rotResult .ror .d word carry 15 =
      (((word.setWidth 32) >>> 15) ||| ((word.setWidth 32) <<< 17)).setWidth 64 := by
  change Value.trunc .d ((Value.trunc .d word >>> 15) ||| (Value.trunc .d word <<< 17)) = _
  rw [truncated .d, truncated .d]
  change (((((word.setWidth 32).setWidth 64) >>> 15) |||
    (((word.setWidth 32).setWidth 64) <<< 17)).setWidth 32).setWidth 64 = _
  let low := word.setWidth 32
  have shr : ((low.setWidth 64) >>> 15).setWidth 32 = low >>> 15 := by
    rw [← BitVec.setWidth_ushiftRight (by decide : 32 ≤ 64)]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  have shl : ((low.setWidth 64) <<< 17).setWidth 32 = low <<< 17 := by
    rw [BitVec.setWidth_shiftLeft_of_le (by decide : 32 ≤ 64)]
    simp
  change (((low.setWidth 64 >>> 15) ||| (low.setWidth 64 <<< 17)).setWidth 32).setWidth 64 = _
  simp only [BitVec.setWidth_or, shr, shl]
  rfl

end Snappy.Crc32c.X86_64
