import SnappyProofs.Crc32c.RISCV64Decode
import SnappyModels.FrameCompressRISCV64

noncomputable section

namespace Snappy.FrameCompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile Encoding Site)

private def r : BitVec 5 → regidx := .Regidx
private def c : BitVec 3 → cregidx := .Cregidx

def crcBase (base : Addr) : Addr := base - 1728
def blockBase (base : Addr) : Addr := base - 1616

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7)⟩,
   ⟨2, .compressed 0xe006, .C_SDSP (0, r 1)⟩,
   ⟨4, .compressed 0xe426, .C_SDSP (1, r 9)⟩,
   ⟨6, .compressed 0xe84a, .C_SDSP (2, r 18)⟩,
   ⟨8, .compressed 0xec4e, .C_SDSP (3, r 19)⟩,
   ⟨10, .compressed 0xf052, .C_SDSP (4, r 20)⟩,
   ⟨12, .compressed 0xf456, .C_SDSP (5, r 21)⟩,
   ⟨14, .compressed 0xf85a, .C_SDSP (6, r 22)⟩,
   ⟨16, .compressed 0xfc5e, .C_SDSP (7, r 23)⟩,
   ⟨18, .compressed 0xe0e2, .C_SDSP (8, r 24)⟩,
   ⟨20, .base 0x00853283, .LOAD (8, r 10, r 5, false, 8)⟩,
   ⟨24, .base 0x005504b3, .RTYPE (r 5, r 10, r 9, .ADD)⟩,
   ⟨28, .base 0x01053903, .LOAD (16, r 10, r 18, false, 8)⟩,
   ⟨32, .compressed 0x89ae, .C_MV (r 19, r 11)⟩,
   ⟨34, .compressed 0x8a32, .C_MV (r 20, r 12)⟩,
   ⟨36, .base 0x0009b283, .LOAD (0, r 19, r 5, false, 8)⟩,
   ⟨40, .compressed 0x636d, .C_LUI (27, r 6)⟩,
   ⟨42, .base 0xad830313, .ITYPE (-1320, r 6, r 6, .ADDI)⟩,
   ⟨46, .base 0x1862e463, .BTYPE (392, r 6, r 5, .BLTU)⟩,
   ⟨50, .compressed 0x62c1, .C_LUI (16, r 5)⟩,
   ⟨52, .compressed 0x12fd, .C_ADDI (-1, r 5)⟩,
   ⟨54, .compressed 0x92ca, .C_ADD (r 5, r 18)⟩,
   ⟨56, .base 0x0102d293, .SHIFTIOP (16, r 5, r 5, .SRLI)⟩,
   ⟨60, .compressed 0x028e, .C_SLLI (3, r 5)⟩,
   ⟨62, .compressed 0x92ca, .C_ADD (r 5, r 18)⟩,
   ⟨64, .compressed 0x02a9, .C_ADDI (10, r 5)⟩,
   ⟨66, .base 0x000a3303, .LOAD (0, r 20, r 6, false, 8)⟩,
   ⟨70, .compressed 0x43e1, .C_LI (24, r 7)⟩,
   ⟨72, .base 0x16736763, .BTYPE (366, r 7, r 6, .BLTU)⟩,
   ⟨76, .base 0x40730333, .RTYPE (r 7, r 6, r 6, .SUB)⟩,
   ⟨80, .base 0x16536363, .BTYPE (358, r 5, r 6, .BLTU)⟩,
   ⟨84, .base 0x018a0b13, .ITYPE (24, r 20, r 22, .ADDI)⟩,
   ⟨88, .base 0x506152b7, .UTYPE (329237, r 5, .LUI)⟩,
   ⟨92, .base 0xe7328293, .ITYPE (-397, r 5, r 5, .ADDI)⟩,
   ⟨96, .compressed 0x1282, .C_SLLI (32, r 5)⟩,
   ⟨98, .base 0x6ff28293, .ITYPE (1791, r 5, r 5, .ADDI)⟩,
   ⟨102, .base 0x005b3023, .STORE (0, r 5, r 22, 8)⟩,
   ⟨106, .compressed 0x6299, .C_LUI (6, r 5)⟩,
   ⟨108, .base 0x97028293, .ITYPE (-1680, r 5, r 5, .ADDI)⟩,
   ⟨112, .base 0x005b1423, .STORE (8, r 5, r 22, 2)⟩,
   ⟨116, .compressed 0x0b29, .C_ADDI (10, r 22)⟩,
   ⟨118, .compressed 0x62a1, .C_LUI (8, r 5)⟩,
   ⟨120, .compressed 0x02a1, .C_ADDI (8, r 5)⟩,
   ⟨122, .base 0x00598c33, .RTYPE (r 5, r 19, r 24, .ADD)⟩,
   ⟨126, .compressed 0x4a81, .C_LI (0, r 21)⟩,
   ⟨128, .base 0x132af163, .BTYPE (290, r 18, r 21, .BGEU)⟩,
   ⟨132, .base 0x41590bb3, .RTYPE (r 21, r 18, r 23, .SUB)⟩,
   ⟨136, .compressed 0x62c1, .C_LUI (16, r 5)⟩,
   ⟨138, .base 0x005be363, .BTYPE (6, r 5, r 23, .BLTU)⟩,
   ⟨142, .compressed 0x8b96, .C_MV (r 23, r 5)⟩,
   ⟨144, .base 0x015482b3, .RTYPE (r 21, r 9, r 5, .ADD)⟩,
   ⟨148, .compressed 0xe896, .C_SDSP (10, r 5)⟩,
   ⟨150, .compressed 0xecde, .C_SDSP (11, r 23)⟩,
   ⟨152, .compressed 0x0888, .C_ADDI4SPN (c 2, 20)⟩,
   ⟨154, .compressed 0x108c, .C_ADDI4SPN (c 3, 24)⟩,
   ⟨156, .base 0x8a5ff0ef, .JAL (-1884, r 1)⟩,
   ⟨160, .compressed 0x8562, .C_MV (r 10, r 24)⟩,
   ⟨162, .compressed 0x82de, .C_MV (r 5, r 23)⟩,
   ⟨164, .base 0x08000313, .ITYPE (128, r 0, r 6, .ADDI)⟩,
   ⟨168, .base 0x0062ea63, .BTYPE (20, r 6, r 5, .BLTU)⟩,
   ⟨172, .base 0x0802e313, .ITYPE (128, r 5, r 6, .ORI)⟩,
   ⟨176, .base 0x00650023, .STORE (0, r 6, r 10, 1)⟩,
   ⟨180, .compressed 0x0505, .C_ADDI (1, r 10)⟩,
   ⟨182, .base 0x0072d293, .SHIFTIOP (7, r 5, r 5, .SRLI)⟩,
   ⟨186, .compressed 0xb7ed, .C_J (-11)⟩,
   ⟨188, .base 0x00550023, .STORE (0, r 5, r 10, 1)⟩,
   ⟨192, .compressed 0x0505, .C_ADDI (1, r 10)⟩,
   ⟨194, .compressed 0xf4aa, .C_SDSP (13, r 10)⟩,
   ⟨196, .compressed 0x0888, .C_ADDI4SPN (c 2, 20)⟩,
   ⟨198, .base 0x00898593, .ITYPE (8, r 19, r 11, .ADDI)⟩,
   ⟨202, .compressed 0x10b0, .C_ADDI4SPN (c 4, 26)⟩,
   ⟨204, .base 0x8e5ff0ef, .JAL (-1820, r 1)⟩,
   ⟨208, .compressed 0x73a6, .C_LDSP (13, r 7)⟩,
   ⟨210, .base 0x418383b3, .RTYPE (r 24, r 7, r 7, .SUB)⟩,
   ⟨214, .base 0x003bde13, .SHIFTIOP (3, r 23, r 28, .SRLI)⟩,
   ⟨218, .base 0x41cb8e33, .RTYPE (r 28, r 23, r 28, .SUB)⟩,
   ⟨222, .compressed 0x7e86, .C_LDSP (12, r 29)⟩,
   ⟨224, .base 0x05c3ff63, .BTYPE (94, r 28, r 7, .BGEU)⟩,
   ⟨228, .base 0x00438293, .ITYPE (4, r 7, r 5, .ADDI)⟩,
   ⟨232, .compressed 0x02a2, .C_SLLI (8, r 5)⟩,
   ⟨234, .base 0x005b0023, .STORE (0, r 5, r 22, 1)⟩,
   ⟨238, .base 0x0082d313, .SHIFTIOP (8, r 5, r 6, .SRLI)⟩,
   ⟨242, .base 0x006b00a3, .STORE (1, r 6, r 22, 1)⟩,
   ⟨246, .base 0x0102d313, .SHIFTIOP (16, r 5, r 6, .SRLI)⟩,
   ⟨250, .base 0x006b0123, .STORE (2, r 6, r 22, 1)⟩,
   ⟨254, .base 0x0182d313, .SHIFTIOP (24, r 5, r 6, .SRLI)⟩,
   ⟨258, .base 0x006b01a3, .STORE (3, r 6, r 22, 1)⟩,
   ⟨262, .compressed 0x0b11, .C_ADDI (4, r 22)⟩,
   ⟨264, .base 0x01db0023, .STORE (0, r 29, r 22, 1)⟩,
   ⟨268, .base 0x008ed313, .SHIFTIOP (8, r 29, r 6, .SRLI)⟩,
   ⟨272, .base 0x006b00a3, .STORE (1, r 6, r 22, 1)⟩,
   ⟨276, .base 0x010ed313, .SHIFTIOP (16, r 29, r 6, .SRLI)⟩,
   ⟨280, .base 0x006b0123, .STORE (2, r 6, r 22, 1)⟩,
   ⟨284, .base 0x018ed313, .SHIFTIOP (24, r 29, r 6, .SRLI)⟩,
   ⟨288, .base 0x006b01a3, .STORE (3, r 6, r 22, 1)⟩,
   ⟨292, .compressed 0x0b11, .C_ADDI (4, r 22)⟩,
   ⟨294, .compressed 0x8f62, .C_MV (r 30, r 24)⟩,
   ⟨296, .base 0x00038a63, .BTYPE (20, r 0, r 7, .BEQ)⟩,
   ⟨300, .base 0x000f4303, .LOAD (0, r 30, r 6, true, 1)⟩,
   ⟨304, .base 0x006b0023, .STORE (0, r 6, r 22, 1)⟩,
   ⟨308, .compressed 0x0f05, .C_ADDI (1, r 30)⟩,
   ⟨310, .compressed 0x0b05, .C_ADDI (1, r 22)⟩,
   ⟨312, .compressed 0x13fd, .C_ADDI (-1, r 7)⟩,
   ⟨314, .compressed 0xb7fd, .C_J (-9)⟩,
   ⟨316, .compressed 0xa08d, .C_J (49)⟩,
   ⟨318, .base 0x004b8293, .ITYPE (4, r 23, r 5, .ADDI)⟩,
   ⟨322, .compressed 0x02a2, .C_SLLI (8, r 5)⟩,
   ⟨324, .base 0x0012e293, .ITYPE (1, r 5, r 5, .ORI)⟩,
   ⟨328, .base 0x005b0023, .STORE (0, r 5, r 22, 1)⟩,
   ⟨332, .base 0x0082d313, .SHIFTIOP (8, r 5, r 6, .SRLI)⟩,
   ⟨336, .base 0x006b00a3, .STORE (1, r 6, r 22, 1)⟩,
   ⟨340, .base 0x0102d313, .SHIFTIOP (16, r 5, r 6, .SRLI)⟩,
   ⟨344, .base 0x006b0123, .STORE (2, r 6, r 22, 1)⟩,
   ⟨348, .base 0x0182d313, .SHIFTIOP (24, r 5, r 6, .SRLI)⟩,
   ⟨352, .base 0x006b01a3, .STORE (3, r 6, r 22, 1)⟩,
   ⟨356, .compressed 0x0b11, .C_ADDI (4, r 22)⟩,
   ⟨358, .base 0x01db0023, .STORE (0, r 29, r 22, 1)⟩,
   ⟨362, .base 0x008ed313, .SHIFTIOP (8, r 29, r 6, .SRLI)⟩,
   ⟨366, .base 0x006b00a3, .STORE (1, r 6, r 22, 1)⟩,
   ⟨370, .base 0x010ed313, .SHIFTIOP (16, r 29, r 6, .SRLI)⟩,
   ⟨374, .base 0x006b0123, .STORE (2, r 6, r 22, 1)⟩,
   ⟨378, .base 0x018ed313, .SHIFTIOP (24, r 29, r 6, .SRLI)⟩,
   ⟨382, .base 0x006b01a3, .STORE (3, r 6, r 22, 1)⟩,
   ⟨386, .compressed 0x0b11, .C_ADDI (4, r 22)⟩,
   ⟨388, .base 0x01548f33, .RTYPE (r 21, r 9, r 30, .ADD)⟩,
   ⟨392, .compressed 0x83de, .C_MV (r 7, r 23)⟩,
   ⟨394, .base 0x00038a63, .BTYPE (20, r 0, r 7, .BEQ)⟩,
   ⟨398, .base 0x000f4303, .LOAD (0, r 30, r 6, true, 1)⟩,
   ⟨402, .base 0x006b0023, .STORE (0, r 6, r 22, 1)⟩,
   ⟨406, .compressed 0x0f05, .C_ADDI (1, r 30)⟩,
   ⟨408, .compressed 0x0b05, .C_ADDI (1, r 22)⟩,
   ⟨410, .compressed 0x13fd, .C_ADDI (-1, r 7)⟩,
   ⟨412, .compressed 0xb7fd, .C_J (-9)⟩,
   ⟨414, .compressed 0x9ade, .C_ADD (r 21, r 23)⟩,
   ⟨416, .compressed 0xb5c5, .C_J (-144)⟩,
   ⟨418, .base 0x414b02b3, .RTYPE (r 20, r 22, r 5, .SUB)⟩,
   ⟨422, .compressed 0x12a1, .C_ADDI (-24, r 5)⟩,
   ⟨424, .compressed 0x4361, .C_LI (24, r 6)⟩,
   ⟨426, .base 0x006a3423, .STORE (8, r 6, r 20, 8)⟩,
   ⟨430, .base 0x005a3823, .STORE (16, r 5, r 20, 8)⟩,
   ⟨434, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨436, .compressed 0xa011, .C_J (2)⟩,
   ⟨438, .compressed 0x4505, .C_LI (1, r 10)⟩,
   ⟨440, .compressed 0x6082, .C_LDSP (0, r 1)⟩,
   ⟨442, .compressed 0x64a2, .C_LDSP (1, r 9)⟩,
   ⟨444, .compressed 0x6942, .C_LDSP (2, r 18)⟩,
   ⟨446, .compressed 0x69e2, .C_LDSP (3, r 19)⟩,
   ⟨448, .compressed 0x7a02, .C_LDSP (4, r 20)⟩,
   ⟨450, .compressed 0x7aa2, .C_LDSP (5, r 21)⟩,
   ⟨452, .compressed 0x7b42, .C_LDSP (6, r 22)⟩,
   ⟨454, .compressed 0x7be2, .C_LDSP (7, r 23)⟩,
   ⟨456, .compressed 0x6c06, .C_LDSP (8, r 24)⟩,
   ⟨458, .compressed 0x6165, .C_ADDI16SP (7)⟩,
   ⟨460, .compressed 0x8082, .C_JR (r 1)⟩]

theorem sites_image : sites.map (fun site => site.encoding.bytes) = Snappy.FrameCompress.Image.riscv64Instructions := by
  decide +kernel

theorem siteFits : ∀ site ∈ sites, site.offset + site.encoding.bytes.length ≤ 462 := by
  decide +kernel

private theorem decodeReg (word : BitVec 5) (m : RegisterMachine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pauseEnabled (m : RegisterMachine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 120000000 in
set_option linter.unusedSimpArgs false in
theorem decodedAt (m : RegisterMachine) (profile : DecodeProfile m) {site : Site} (member : site ∈ sites) :
    site.encoding.decode.run m = .ok site.instruction m := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have zicfilp := zicfilp_disabled_in_machine m profile.privilege profile.security
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
      compressed, zicfilp, pauseEnabled, ↓reduceIte]
    try rfl

end Snappy.FrameCompress.RISCV64
