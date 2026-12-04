import SnappyProofs.UncompressBlock.X86_64Memory
import SnappyProofs.CompressBlock.X86_64Prefix

namespace Snappy.CompressBlock.X86_64

open X86

theorem read_saved_word (m : Mem) (dst value : Val) :
    (m.writeSize .q dst value).readSize .q dst = value := by
  change (m.writeN dst value 8).readN dst 8 = value
  apply BitVec.eq_of_getLsbD_eq
  intro bit within
  let byte := bit / 8
  let low := bit % 8
  have byteFits : byte < 8 := by dsimp only [byte]; omega
  have lowFits : low < 8 := by dsimp only [low]; omega
  have index : 8 * byte + low = bit := by dsimp only [byte, low]; omega
  have first := Snappy.UncompressBlock.X86_64.readN_inside (m.writeN dst value 8) dst 8 byte byteFits (by decide)
  have last := Snappy.UncompressBlock.X86_64.read_writeN_inside m dst value 8 byte byteFits (by decide)
  have bits := congrArg (fun u : BitVec 8 => u.getLsbD low) (first.trans last)
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, lowFits,
    index, decide_true, Bool.true_and] at bits
  exact bits

theorem readWord_stable {m n : Mem} {address : Val}
    (every : ∀ i < 8, n.read (address + BitVec.ofNat 64 i) = m.read (address + BitVec.ofNat 64 i)) :
    n.readSize .q address = m.readSize .q address := by
  exact Mem.readN_congr n m address 8 every

theorem word_write_frame {m : Mem} {address dest value : Val}
    (outside : ∀ i < 8, ¬ContainsByte dest 8 (address + BitVec.ofNat 64 i)) :
    (m.writeSize .q dest value).readSize .q address = m.readSize .q address := by
  apply readWord_stable
  intro i within
  exact preserve_read_outside_writeN m dest _ value 8 (outside i within)

end Snappy.CompressBlock.X86_64
