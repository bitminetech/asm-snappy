import EthLib.Networking.Snappy.Encode

namespace Snappy.CompressBlock

open EthLib.Networking.Snappy

/-- Arithmetic performed by the copy-two tag path, before its byte store. -/
def copyTwoTag (len : Nat) : Nat :=
  ((len - 1) <<< 2) ||| 2

/-- Arithmetic performed by the copy-one tag path, before its byte store. -/
def copyOneTag (offset len : Nat) : Nat :=
  (((offset >>> 8) <<< 5) ||| ((len - 4) <<< 2)) ||| 1

theorem copy_two_tag_arithmetic (len : Nat) :
    copyTwoTag len = 2 + (len - 1) * 4 := by
  unfold copyTwoTag
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by decide : 2 < 2 ^ 2), Nat.shiftLeft_eq]
  omega

theorem copy_one_tag_arithmetic (offset len : Nat) (small : len ≤ 11) :
    copyOneTag offset len = 1 + (len - 4) * 4 + offset / 256 * 32 := by
  unfold copyOneTag
  have low : ((len - 4) <<< 2) + 1 < 2 ^ 5 := by
    rw [Nat.shiftLeft_eq]
    omega
  rw [Nat.or_assoc, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2 ^ 2),
    ← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

theorem copy_two_element (offset len : Nat) :
    [UInt8.ofNat (copyTwoTag len), UInt8.ofNat (offset % 256), UInt8.ofNat (offset / 256)] =
      copyTwo offset len := by
  rw [copy_two_tag_arithmetic]
  rfl

theorem copy_one_element (offset len : Nat) (small : len ≤ 11) :
    [UInt8.ofNat (copyOneTag offset len), UInt8.ofNat (offset % 256)] = copyOne offset len := by
  rw [copy_one_tag_arithmetic offset len small]
  rfl

end Snappy.CompressBlock
