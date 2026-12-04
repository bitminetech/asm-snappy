import SnappyProofs.ReadLength.RISCV64Image

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

private theorem adjacent {bits : Nat} (w : BitVec bits) (start upper lower : Nat) :
    (w.extractLsb' (start + lower) upper).append (w.extractLsb' start lower) =
      w.extractLsb' start (upper + lower) :=
  BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' rfl

private theorem join16 (w : BitVec 16) :
    ((w >>> 8).setWidth 8).append (w.setWidth 8) = w := by
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.setWidth_eq_extractLsb' (by decide),
    adjacent w 0 8 8]
  rw [BitVec.extractLsb'_eq_cast (by decide)]
  rfl

private theorem join32 (w : BitVec 32) :
    ((((w >>> 24).setWidth 8).append ((w >>> 16).setWidth 8)).append
      ((w >>> 8).setWidth 8)).append (w.setWidth 8) = w := by
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  rw [BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 32),
    adjacent w 16 8 8, adjacent w 8 16 8, adjacent w 0 24 8]
  rw [BitVec.extractLsb'_eq_cast (by decide)]
  rfl

theorem readCompact {p : Placement} {memory : Memory} (image : placedImage p memory)
    {offset : Nat} {w : BitVec 16} (known : (offset, .compressed w) ∈ encodingSites) :
    memory.read16 (p.codeBase + BitVec.ofNat 64 offset) = w := by
  let pc := p.codeBase + BitVec.ofNat 64 offset
  have lo := byteAt image known (i := 0) (show (Encoding.compressed w).bytes[0]? = _ from rfl)
  have hi := byteAt image known (i := 1) (show (Encoding.compressed w).bytes[1]? = _ from rfl)
  change memory.read8 (pc + 0#64) = w.setWidth 8 at lo
  change memory.read8 (pc + 1#64) = (w >>> 8).setWidth 8 at hi
  change memory.read16 pc = w
  unfold Arm64.Memory.read16
  rw [lo, hi]
  exact join16 w

theorem readStandard {p : Placement} {memory : Memory} (image : placedImage p memory)
    {offset : Nat} {w : BitVec 32} (known : (offset, .base w) ∈ encodingSites) :
    memory.read32 (p.codeBase + BitVec.ofNat 64 offset) = w := by
  let pc := p.codeBase + BitVec.ofNat 64 offset
  have a := byteAt image known (i := 0) (show (Encoding.base w).bytes[0]? = _ from rfl)
  have b := byteAt image known (i := 1) (show (Encoding.base w).bytes[1]? = _ from rfl)
  have c := byteAt image known (i := 2) (show (Encoding.base w).bytes[2]? = _ from rfl)
  have d := byteAt image known (i := 3) (show (Encoding.base w).bytes[3]? = _ from rfl)
  change memory.read8 (pc + 0#64) = w.setWidth 8 at a
  change memory.read8 (pc + 1#64) = (w >>> 8).setWidth 8 at b
  change memory.read8 (pc + 2#64) = (w >>> 16).setWidth 8 at c
  change memory.read8 (pc + 3#64) = (w >>> 24).setWidth 8 at d
  change memory.read32 pc = w
  unfold Arm64.Memory.read32
  rw [a, b, c, d]
  exact join32 w

theorem wordPrefix (memory : Memory) (pc : Addr) :
    memory.read16 pc = (memory.read32 pc).setWidth 16 := by
  have whole : (memory.read16 (pc + 2#64)).append (memory.read16 pc) = memory.read32 pc := by
    simp only [Arm64.Memory.read32, Arm64.Memory.read16, BitVec.add_zero, BitVec.add_assoc]
    exact BitVec.append_assoc'
  rw [← whole, BitVec.setWidth_eq_extractLsb' (by decide : 16 ≤ 32)]
  exact BitVec.extractLsb'_append_eq_right.symm

end Snappy.ReadLength.RISCV64
