import SnappyProofs.CompressBlock.X86_64ProbeWords
import SnappyProofs.UncompressBlock.X86_64Memory

namespace Snappy.CompressBlock.X86_64

open X86

/-- Every low dword extracted from the loaded eight-byte refresh window
is the exact dword at its corresponding source position. -/
theorem refresh_dword_slice (m : Mem) (addr : Val) (offset : Nat) (fits : offset ≤ 4) :
    Value.trunc .d (m.readSize .q addr >>> (8 * offset)) =
      m.readSize .d (addr + BitVec.ofNat 64 offset) := by
  let start := addr + BitVec.ofNat 64 offset
  have narrow : Value.trunc .d (m.readSize .d start) = m.readSize .d start := by
    apply BitVec.eq_of_toNat_eq
    rw [truncateNat]
    exact Nat.mod_eq_of_lt (readN_fits m start 4)
  rw [← narrow]
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  rw [Value.trunc_getLsbD, Value.trunc_getLsbD]
  by_cases inWord : bit < 32
  · let byte := bit / 8
    let low := bit % 8
    have byteFits : byte < 4 := by dsimp [byte]; omega
    have lowFits : low < 8 := by dsimp [low]; omega
    have inQword : offset + byte < 8 := by omega
    have index : 8 * byte + low = bit := by dsimp [byte, low]; omega
    have offsetIndex : 8 * (offset + byte) + low = 8 * offset + bit := by omega
    have a := Snappy.UncompressBlock.X86_64.readN_inside m addr 8 (offset + byte) inQword (by decide)
    have b := Snappy.UncompressBlock.X86_64.readN_inside m start 4 byte byteFits (by decide)
    have power : addr + BitVec.ofNat 64 (offset + byte) = start + BitVec.ofNat 64 byte := by
      unfold start
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    rw [power] at a
    have both := congrArg (fun u : BitVec 8 => u.getLsbD low) (a.trans b.symm)
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, lowFits, index, offsetIndex,
      decide_true, Bool.true_and] at both
    simp only [Size.bits, inWord, decide_true, Bool.and_true, BitVec.getLsbD_ushiftRight]
    exact both
  · simp only [Size.bits, inWord, decide_false, Bool.and_false]

end Snappy.CompressBlock.X86_64
