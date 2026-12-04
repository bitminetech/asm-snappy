import SnappyProofs.Crc32c.RISCV64Decode
import SnappyModels.FrameUncompressRISCV64

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile Encoding Site)

private def r : BitVec 5 → regidx := .Regidx
private def c : BitVec 3 → cregidx := .Cregidx

def readerBase (base : Addr) : Addr := base - 2576
def blockBase (base : Addr) : Addr := base - 2496
def crcBase (base : Addr) : Addr := base - 2192

/-- Instruction starts and decodes in the relaxed linked frame decoder. -/
def sites : List Site :=
  [⟨0, .compressed 0x7119, .C_ADDI16SP (-8)⟩,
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
   ⟨32, .base 0x0005b983, .LOAD (0, r 11, r 19, false, 8)⟩,
   ⟨36, .compressed 0x8a32, .C_MV (r 20, r 12)⟩,
   ⟨38, .compressed 0x8ab6, .C_MV (r 21, r 13)⟩,
   ⟨40, .base 0x000a3283, .LOAD (0, r 20, r 5, false, 8)⟩,
   ⟨44, .compressed 0x4361, .C_LI (24, r 6)⟩,
   ⟨46, .base 0x1862ea63, .BTYPE (404, r 6, r 5, .BLTU)⟩,
   ⟨50, .base 0x406282b3, .RTYPE (r 6, r 5, r 5, .SUB)⟩,
   ⟨54, .base 0x1932e663, .BTYPE (396, r 19, r 5, .BLTU)⟩,
   ⟨58, .compressed 0x4b01, .C_LI (0, r 22)⟩,
   ⟨60, .compressed 0x4b81, .C_LI (0, r 23)⟩,
   ⟨62, .base 0x173bf763, .BTYPE (366, r 19, r 23, .BGEU)⟩,
   ⟨66, .base 0x416902b3, .RTYPE (r 22, r 18, r 5, .SUB)⟩,
   ⟨70, .compressed 0x4311, .C_LI (4, r 6)⟩,
   ⟨72, .base 0x1862e763, .BTYPE (398, r 6, r 5, .BLTU)⟩,
   ⟨76, .base 0x016483b3, .RTYPE (r 22, r 9, r 7, .ADD)⟩,
   ⟨80, .base 0x0003ce03, .LOAD (0, r 7, r 28, true, 1)⟩,
   ⟨84, .base 0x0013cc03, .LOAD (1, r 7, r 24, true, 1)⟩,
   ⟨88, .base 0x0023c283, .LOAD (2, r 7, r 5, true, 1)⟩,
   ⟨92, .compressed 0x02a2, .C_SLLI (8, r 5)⟩,
   ⟨94, .base 0x005c6c33, .RTYPE (r 5, r 24, r 24, .OR)⟩,
   ⟨98, .base 0x0033c283, .LOAD (3, r 7, r 5, true, 1)⟩,
   ⟨102, .compressed 0x02c2, .C_SLLI (16, r 5)⟩,
   ⟨104, .base 0x005c6c33, .RTYPE (r 5, r 24, r 24, .OR)⟩,
   ⟨108, .base 0x000b1663, .BTYPE (12, r 0, r 22, .BNE)⟩,
   ⟨112, .base 0x0ff00293, .ITYPE (255, r 0, r 5, .ADDI)⟩,
   ⟨116, .base 0x145e1963, .BTYPE (338, r 5, r 28, .BNE)⟩,
   ⟨120, .base 0xffee0293, .ITYPE (-2, r 28, r 5, .ADDI)⟩,
   ⟨124, .base 0x07d00313, .ITYPE (125, r 0, r 6, .ADDI)⟩,
   ⟨128, .base 0x14537563, .BTYPE (330, r 5, r 6, .BGEU)⟩,
   ⟨132, .base 0x416902b3, .RTYPE (r 22, r 18, r 5, .SUB)⟩,
   ⟨136, .compressed 0x12f1, .C_ADDI (-4, r 5)⟩,
   ⟨138, .base 0x1582e663, .BTYPE (332, r 24, r 5, .BLTU)⟩,
   ⟨142, .compressed 0x0391, .C_ADDI (4, r 7)⟩,
   ⟨144, .base 0x0ff00293, .ITYPE (255, r 0, r 5, .ADDI)⟩,
   ⟨148, .base 0x0c5e0263, .BTYPE (196, r 5, r 28, .BEQ)⟩,
   ⟨152, .compressed 0x4285, .C_LI (1, r 5)⟩,
   ⟨154, .base 0x11c2e663, .BTYPE (268, r 28, r 5, .BLTU)⟩,
   ⟨158, .compressed 0x4291, .C_LI (4, r 5)⟩,
   ⟨160, .base 0x125c6763, .BTYPE (302, r 5, r 24, .BLTU)⟩,
   ⟨164, .base 0x0003ce83, .LOAD (0, r 7, r 29, true, 1)⟩,
   ⟨168, .base 0x0013c283, .LOAD (1, r 7, r 5, true, 1)⟩,
   ⟨172, .compressed 0x02a2, .C_SLLI (8, r 5)⟩,
   ⟨174, .base 0x005eeeb3, .RTYPE (r 5, r 29, r 29, .OR)⟩,
   ⟨178, .base 0x0023c283, .LOAD (2, r 7, r 5, true, 1)⟩,
   ⟨182, .compressed 0x02c2, .C_SLLI (16, r 5)⟩,
   ⟨184, .base 0x005eeeb3, .RTYPE (r 5, r 29, r 29, .OR)⟩,
   ⟨188, .base 0x0033c283, .LOAD (3, r 7, r 5, true, 1)⟩,
   ⟨192, .compressed 0x02e2, .C_SLLI (24, r 5)⟩,
   ⟨194, .base 0x005eeeb3, .RTYPE (r 5, r 29, r 29, .OR)⟩,
   ⟨198, .compressed 0xf8f6, .C_SDSP (14, r 29)⟩,
   ⟨200, .compressed 0x0391, .C_ADDI (4, r 7)⟩,
   ⟨202, .base 0xffcc0f13, .ITYPE (-4, r 24, r 30, .ADDI)⟩,
   ⟨206, .base 0x41798fb3, .RTYPE (r 23, r 19, r 31, .SUB)⟩,
   ⟨210, .base 0x020e0763, .BTYPE (46, r 0, r 28, .BEQ)⟩,
   ⟨214, .compressed 0x62c1, .C_LUI (16, r 5)⟩,
   ⟨216, .base 0x0fe2eb63, .BTYPE (246, r 30, r 5, .BLTU)⟩,
   ⟨220, .base 0x0fefef63, .BTYPE (254, r 30, r 31, .BLTU)⟩,
   ⟨224, .base 0x018a0293, .ITYPE (24, r 20, r 5, .ADDI)⟩,
   ⟨228, .compressed 0x92de, .C_ADD (r 5, r 23)⟩,
   ⟨230, .compressed 0xf096, .C_SDSP (12, r 5)⟩,
   ⟨232, .compressed 0xf4fa, .C_SDSP (13, r 30)⟩,
   ⟨234, .base 0x000f0a63, .BTYPE (20, r 0, r 30, .BEQ)⟩,
   ⟨238, .base 0x0003c303, .LOAD (0, r 7, r 6, true, 1)⟩,
   ⟨242, .base 0x00628023, .STORE (0, r 6, r 5, 1)⟩,
   ⟨246, .compressed 0x0385, .C_ADDI (1, r 7)⟩,
   ⟨248, .compressed 0x0285, .C_ADDI (1, r 5)⟩,
   ⟨250, .compressed 0x1f7d, .C_ADDI (-1, r 30)⟩,
   ⟨252, .compressed 0xb7fd, .C_J (-9)⟩,
   ⟨254, .compressed 0xa091, .C_J (34)⟩,
   ⟨256, .compressed 0xe89e, .C_SDSP (10, r 7)⟩,
   ⟨258, .compressed 0xecfa, .C_SDSP (11, r 30)⟩,
   ⟨260, .compressed 0x0888, .C_ADDI4SPN (c 2, 20)⟩,
   ⟨262, .compressed 0x108c, .C_ADDI4SPN (c 3, 24)⟩,
   ⟨264, .base 0xce8ff0ef, .JAL (-2840, r 1)⟩,
   ⟨268, .compressed 0xe94d, .C_BNEZ (89, c 2)⟩,
   ⟨270, .compressed 0x7386, .C_LDSP (12, r 7)⟩,
   ⟨272, .compressed 0x7e26, .C_LDSP (13, r 28)⟩,
   ⟨274, .compressed 0x62c1, .C_LUI (16, r 5)⟩,
   ⟨276, .base 0x0a72ed63, .BTYPE (186, r 7, r 5, .BLTU)⟩,
   ⟨280, .base 0x417982b3, .RTYPE (r 23, r 19, r 5, .SUB)⟩,
   ⟨284, .base 0x0a72ef63, .BTYPE (190, r 7, r 5, .BLTU)⟩,
   ⟨288, .compressed 0x62c6, .C_LDSP (10, r 5)⟩,
   ⟨290, .compressed 0x92f2, .C_ADD (r 5, r 28)⟩,
   ⟨292, .compressed 0xe896, .C_SDSP (10, r 5)⟩,
   ⟨294, .compressed 0x62e6, .C_LDSP (11, r 5)⟩,
   ⟨296, .base 0x41c282b3, .RTYPE (r 28, r 5, r 5, .SUB)⟩,
   ⟨300, .compressed 0xec96, .C_SDSP (11, r 5)⟩,
   ⟨302, .base 0x018a0293, .ITYPE (24, r 20, r 5, .ADDI)⟩,
   ⟨306, .compressed 0x92de, .C_ADD (r 5, r 23)⟩,
   ⟨308, .compressed 0xf096, .C_SDSP (12, r 5)⟩,
   ⟨310, .compressed 0xf49e, .C_SDSP (13, r 7)⟩,
   ⟨312, .compressed 0x0888, .C_ADDI4SPN (c 2, 20)⟩,
   ⟨314, .compressed 0x108c, .C_ADDI4SPN (c 3, 24)⟩,
   ⟨316, .base 0xd04ff0ef, .JAL (-2812, r 1)⟩,
   ⟨320, .compressed 0xed3d, .C_BNEZ (63, c 2)⟩,
   ⟨322, .compressed 0x1088, .C_ADDI4SPN (c 2, 24)⟩,
   ⟨324, .compressed 0x088c, .C_ADDI4SPN (c 3, 20)⟩,
   ⟨326, .base 0xe2aff0ef, .JAL (-2518, r 1)⟩,
   ⟨330, .compressed 0x62c6, .C_LDSP (10, r 5)⟩,
   ⟨332, .compressed 0x7346, .C_LDSP (14, r 6)⟩,
   ⟨334, .base 0x08629263, .BTYPE (132, r 6, r 5, .BNE)⟩,
   ⟨338, .compressed 0x72a6, .C_LDSP (13, r 5)⟩,
   ⟨340, .compressed 0x9b96, .C_ADD (r 23, r 5)⟩,
   ⟨342, .compressed 0xa881, .C_J (40)⟩,
   ⟨344, .compressed 0x4299, .C_LI (6, r 5)⟩,
   ⟨346, .base 0x065c1663, .BTYPE (108, r 5, r 24, .BNE)⟩,
   ⟨350, .base 0x0003c283, .LOAD (0, r 7, r 5, true, 1)⟩,
   ⟨354, .base 0x07300313, .ITYPE (115, r 0, r 6, .ADDI)⟩,
   ⟨358, .base 0x06629063, .BTYPE (96, r 6, r 5, .BNE)⟩,
   ⟨362, .base 0x0013c283, .LOAD (1, r 7, r 5, true, 1)⟩,
   ⟨366, .base 0x04e00313, .ITYPE (78, r 0, r 6, .ADDI)⟩,
   ⟨370, .base 0x04629a63, .BTYPE (84, r 6, r 5, .BNE)⟩,
   ⟨374, .base 0x0023c283, .LOAD (2, r 7, r 5, true, 1)⟩,
   ⟨378, .base 0x06100313, .ITYPE (97, r 0, r 6, .ADDI)⟩,
   ⟨382, .base 0x04629463, .BTYPE (72, r 6, r 5, .BNE)⟩,
   ⟨386, .base 0x0033c283, .LOAD (3, r 7, r 5, true, 1)⟩,
   ⟨390, .base 0x05000313, .ITYPE (80, r 0, r 6, .ADDI)⟩,
   ⟨394, .base 0x02629e63, .BTYPE (60, r 6, r 5, .BNE)⟩,
   ⟨398, .base 0x0043c283, .LOAD (4, r 7, r 5, true, 1)⟩,
   ⟨402, .base 0x07000313, .ITYPE (112, r 0, r 6, .ADDI)⟩,
   ⟨406, .base 0x02629863, .BTYPE (48, r 6, r 5, .BNE)⟩,
   ⟨410, .base 0x0053c283, .LOAD (5, r 7, r 5, true, 1)⟩,
   ⟨414, .base 0x05900313, .ITYPE (89, r 0, r 6, .ADDI)⟩,
   ⟨418, .base 0x02629263, .BTYPE (36, r 6, r 5, .BNE)⟩,
   ⟨422, .compressed 0x9b62, .C_ADD (r 22, r 24)⟩,
   ⟨424, .compressed 0x0b11, .C_ADDI (4, r 22)⟩,
   ⟨426, .compressed 0xbd51, .C_J (-182)⟩,
   ⟨428, .base 0x016ab023, .STORE (0, r 22, r 21, 8)⟩,
   ⟨432, .compressed 0x42e1, .C_LI (24, r 5)⟩,
   ⟨434, .base 0x005a3423, .STORE (8, r 5, r 20, 8)⟩,
   ⟨438, .base 0x013a3823, .STORE (16, r 19, r 20, 8)⟩,
   ⟨442, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨444, .compressed 0xa005, .C_J (16)⟩,
   ⟨446, .compressed 0x4509, .C_LI (2, r 10)⟩,
   ⟨448, .compressed 0xa831, .C_J (14)⟩,
   ⟨450, .compressed 0x4505, .C_LI (1, r 10)⟩,
   ⟨452, .compressed 0xa821, .C_J (12)⟩,
   ⟨454, .compressed 0x4511, .C_LI (4, r 10)⟩,
   ⟨456, .compressed 0xa811, .C_J (10)⟩,
   ⟨458, .compressed 0x4515, .C_LI (5, r 10)⟩,
   ⟨460, .compressed 0xa801, .C_J (8)⟩,
   ⟨462, .compressed 0x4519, .C_LI (6, r 10)⟩,
   ⟨464, .compressed 0xa031, .C_J (6)⟩,
   ⟨466, .compressed 0x451d, .C_LI (7, r 10)⟩,
   ⟨468, .compressed 0xa021, .C_J (4)⟩,
   ⟨470, .compressed 0x4521, .C_LI (8, r 10)⟩,
   ⟨472, .compressed 0xa011, .C_J (2)⟩,
   ⟨474, .compressed 0x4525, .C_LI (9, r 10)⟩,
   ⟨476, .compressed 0x6082, .C_LDSP (0, r 1)⟩,
   ⟨478, .compressed 0x64a2, .C_LDSP (1, r 9)⟩,
   ⟨480, .compressed 0x6942, .C_LDSP (2, r 18)⟩,
   ⟨482, .compressed 0x69e2, .C_LDSP (3, r 19)⟩,
   ⟨484, .compressed 0x7a02, .C_LDSP (4, r 20)⟩,
   ⟨486, .compressed 0x7aa2, .C_LDSP (5, r 21)⟩,
   ⟨488, .compressed 0x7b42, .C_LDSP (6, r 22)⟩,
   ⟨490, .compressed 0x7be2, .C_LDSP (7, r 23)⟩,
   ⟨492, .compressed 0x6c06, .C_LDSP (8, r 24)⟩,
   ⟨494, .compressed 0x6109, .C_ADDI16SP (8)⟩,
   ⟨496, .compressed 0x8082, .C_JR (r 1)⟩]

theorem sites_image : sites.map (fun site => site.encoding.bytes) = RISCV64Image.riscv64Instructions := by
  decide +kernel

theorem siteFits : ∀ site ∈ sites, site.offset + site.encoding.bytes.length ≤ 498 := by decide +kernel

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
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
      compressed, zicfilp, pauseEnabled, ↓reduceIte]
    try rfl

end Snappy.FrameUncompress.RISCV64
