import SnappyModels.Crc32cTable

namespace SnappyProofs.Crc32c

/-- One reflected Castagnoli division step. -/
def reflectedBit (acc : UInt32) : UInt32 :=
  (acc >>> 1) ^^^ (if acc &&& 1 == 1 then 0x82f63b78 else 0)

def tableEntry (index : UInt8) : UInt32 :=
  (List.replicate 8 ()).foldl (fun acc _ => reflectedBit acc) index.toUInt32

set_option maxRecDepth 8192 in
theorem table_image_correct : ∀ index : Fin 256,
    SnappyModels.Crc32c.tableWords[index.val]! = tableEntry (UInt8.ofNat index.val) := by
  decide +kernel

end SnappyProofs.Crc32c
