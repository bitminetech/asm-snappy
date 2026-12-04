import SnappyProofs.FrameCompressSize.EthLib
import SnappyModels.FrameCompressSize

namespace Snappy.FrameCompressSize.RISCV64

abbrev Word := BitVec 64

def byteOffsets : List Nat :=
  (Image.riscv64Instructions.foldl (fun (pos, offsets) bytes => (pos + bytes.length, offsets ++ [pos]))
    (0, [])).2

theorem byte_offsets :
    byteOffsets = [0, 2, 4, 6, 8, 12, 16, 18, 22, 24, 28, 32, 34, 36, 38] := by
  decide +kernel

def firstRound (count : Word) : Word := count + 65535#64

def overhead (count : Word) : Word :=
  (((firstRound count) >>> 16) <<< 3) + 34#64

def total (count : Word) : Word := count + overhead count

theorem first_branch (count : Word) :
    (firstRound count).ult count = carry count 65535#64 :=
  sum_less_iff_carry count 65535#64

theorem second_branch (count : Word) :
    (overhead count + count).ult count = carry count (overhead count) := by
  rw [BitVec.add_comm]
  exact sum_less_iff_carry count (overhead count)

/-- The exact local path indices once the two unsigned branch conditions
have been evaluated. Both refusal paths jump to the second RET sequence. -/
def sites (count : Word) : List Nat :=
  if carry count 65535#64 then
    [0, 1, 2, 3, 4, 13, 14]
  else if carry count (overhead count) then
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14]
  else
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

theorem site_bound (count : Word) : (sites count).length ≤ 13 := by
  unfold sites
  split
  · decide
  · split <;> decide

theorem sites_in_image (count : Word) :
    ∀ i ∈ sites count, i < Image.riscv64Instructions.length := by
  intro i member
  unfold sites at member
  split at member
  · simp [Image.riscv64Instructions] at member ⊢
    omega
  · split at member <;> simp [Image.riscv64Instructions] at member ⊢ <;> omega

theorem image_effect (count : Word) :
    SnappyReference.frameCompressSize count.toNat =
      if (sites count).contains 10 then .ok (total count).toNat else .error .tooLarge := by
  rw [← checkedWords_agrees_with_reference count]
  by_cases round : carry count 65535#64 = true
  · simp [sites, checkedWords, round]
  · by_cases fits : carry count (overhead count) = true
    · simp only [overhead, firstRound] at fits
      simp [sites, checkedWords, round, fits, firstRound, overhead]
    · have refuses : carry count (overhead count) = false := by cases h : carry count (overhead count) <;> simp_all
      simp only [overhead, firstRound] at refuses
      simp [sites, checkedWords, round, refuses, firstRound, overhead, total]

end Snappy.FrameCompressSize.RISCV64
