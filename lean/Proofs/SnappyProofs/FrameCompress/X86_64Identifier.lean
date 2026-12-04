import SnappyProofs.FrameCompress.X86_64Start
import SnappyProofs.UncompressBlock.X86_64Memory

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.CompressBlock.X86_64 (ContainsByte preserve_read_outside_writeN)
open EthLib.Networking.Snappy (streamIdentifier)

private theorem identifier_length : streamIdentifier.length = 10 := rfl

private theorem identifier_low : ∀ j : Fin 8,
    (0x50614e73000006ff#64 >>> (8 * j.val)).setWidth 8 =
      (streamIdentifier[j.val]'(by rw [identifier_length]; exact Nat.lt_trans j.isLt (by decide))).toBitVec := by
  decide +kernel

private theorem identifier_high : ∀ j : Fin 2,
    (0x5970#64 >>> (8 * j.val)).setWidth 8 =
      (streamIdentifier[8 + j.val]'(by rw [identifier_length]; have := j.isLt; omega)).toBitVec := by
  decide +kernel

theorem streamIdentifier_exact {s : Invocation} {before after : Cpu}
    (result : SuccessfulStart s before after) (p : PrefixResult s before) :
    ∀ i (within : i < streamIdentifier.length),
      after.mem.read (targetAt s 24 + BitVec.ofNat 64 i) = (streamIdentifier[i]).toBitVec := by
  intro i within
  have literalLength : i < 10 := within
  rw [result.initialized.mem, identifierMemory, p.output]
  by_cases inWord : i < 8
  · have out : ¬ContainsByte (s.place.target + 32#64) 2 (targetAt s 24 + BitVec.ofNat 64 i) := by
      rintro ⟨j, hj, eq⟩
      unfold targetAt at eq
      bv_omega
    change ((before.mem.writeN (s.place.target + 24#64) 0x50614e73000006ff#64 8).writeN
      (s.place.target + 32#64) 0x5970#64 2).read (targetAt s 24 + BitVec.ofNat 64 i) = _
    rw [preserve_read_outside_writeN _ _ _ _ _ out]
    have get := Snappy.UncompressBlock.X86_64.read_writeN_inside before.mem (targetAt s 24)
      0x50614e73000006ff#64 8 i inWord (by decide)
    exact get.trans (identifier_low ⟨i, inWord⟩)
  · let j := i - 8
    have fits : j < 2 := by dsimp [j]; omega
    have add : 8 + j = i := by dsimp [j]; omega
    have later : targetAt s 24 + BitVec.ofNat 64 i = (s.place.target + 32#64) + BitVec.ofNat 64 j := by
      rw [← add, BitVec.ofNat_add]
      unfold targetAt
      rw [← BitVec.add_assoc, BitVec.add_assoc s.place.target 24#64 8#64]
      rfl
    rw [later]
    change ((before.mem.writeN (s.place.target + 24#64) 0x50614e73000006ff#64 8).writeN
      (s.place.target + 32#64) 0x5970#64 2).read (s.place.target + 32#64 + BitVec.ofNat 64 j) = _
    rw [Snappy.UncompressBlock.X86_64.read_writeN_inside _ _ _ 2 j fits (by decide)]
    have value := identifier_high ⟨j, fits⟩
    have same := congrArg (fun n => (streamIdentifier[n]?.map UInt8.toBitVec)) add
    rw [List.getElem?_eq_getElem (by rw [identifier_length]; omega), List.getElem?_eq_getElem within,
      Option.map_some, Option.map_some, Option.some.injEq] at same
    exact value.trans same

end Snappy.FrameCompress.X86_64
