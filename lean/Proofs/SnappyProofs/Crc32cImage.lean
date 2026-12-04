import SnappyModels.Crc32cTable
import SnappyProofs.Crc32c

namespace SnappyProofs.Crc32c

set_option maxRecDepth 8192 in
theorem table_image_correct : ∀ index : Fin 256,
    SnappyModels.Crc32c.tableWords[index.val]! = tableEntry (UInt8.ofNat index.val) := by
  decide +kernel

/-- The RV64 sequence masks the complemented word, rotates in a wider
register, and then discards the bits above the checksum width. -/
theorem rv64_mask (acc : BitVec 32) :
    (let inverse := acc.zeroExtend 64 ^^^ 0xffffffff
     let rotated := (inverse >>> 15) ||| (inverse <<< 17)
     (rotated + 0xa282ead8).truncate 32) =
    (~~~acc).rotateRight 15 + 0xa282ead8 := by
  bv_decide

end SnappyProofs.Crc32c
