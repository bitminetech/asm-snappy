import SnappyProofs.Crc32c.RISCV64Decode
import SnappyModels.CompressRISCV64

noncomputable section

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile Encoding Site)

private def r : BitVec 5 → regidx := .Regidx
private def c : BitVec 3 → cregidx := .Cregidx

def sizeBase (base : Addr) : Addr := base - 64
def encoderBase (base : Addr) : Addr := base - 1120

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
   ⟨36, .compressed 0x52fd, .C_LI ((-1), r 5)⟩,
   ⟨38, .base 0x0202d293, .SHIFTIOP (32, r 5, r 5, .SRLI)⟩,
   ⟨42, .base 0x0922ec63, .BTYPE (152, r 18, r 5, .BLTU)⟩,
   ⟨46, .base 0x0009b283, .LOAD (0, r 19, r 5, false, 8)⟩,
   ⟨50, .compressed 0x6321, .C_LUI (8, r 6)⟩,
   ⟨52, .compressed 0x0321, .C_ADDI (8, r 6)⟩,
   ⟨54, .base 0x0862e463, .BTYPE (136, r 6, r 5, .BLTU)⟩,
   ⟨58, .compressed 0x088c, .C_ADDI4SPN (c 3, 20)⟩,
   ⟨60, .base 0xf85ff0ef, .JAL ((-124), r 1)⟩,
   ⟨64, .compressed 0x62c6, .C_LDSP (10, r 5)⟩,
   ⟨66, .base 0x000a3303, .LOAD (0, r 20, r 6, false, 8)⟩,
   ⟨70, .base 0x06536c63, .BTYPE (120, r 5, r 6, .BLTU)⟩,
   ⟨74, .compressed 0xa039, .C_J 7⟩,
   ⟨76, .compressed 0x0001, .C_NOP 0⟩,
   ⟨78, .compressed 0x0001, .C_NOP 0⟩,
   ⟨80, .compressed 0x0001, .C_NOP 0⟩,
   ⟨82, .compressed 0x0001, .C_NOP 0⟩,
   ⟨84, .compressed 0x0001, .C_NOP 0⟩,
   ⟨86, .compressed 0x0001, .C_NOP 0⟩,
   ⟨88, .base 0x018a0513, .ITYPE (24, r 20, r 10, .ADDI)⟩,
   ⟨92, .compressed 0x82ca, .C_MV (r 5, r 18)⟩,
   ⟨94, .base 0x08000313, .ITYPE (128, r 0, r 6, .ADDI)⟩,
   ⟨98, .base 0x0062ea63, .BTYPE (20, r 6, r 5, .BLTU)⟩,
   ⟨102, .base 0x0802e313, .ITYPE (128, r 5, r 6, .ORI)⟩,
   ⟨106, .base 0x00650023, .STORE (0, r 6, r 10, 1)⟩,
   ⟨110, .compressed 0x0505, .C_ADDI (1, r 10)⟩,
   ⟨112, .base 0x0072d293, .SHIFTIOP (7, r 5, r 5, .SRLI)⟩,
   ⟨116, .compressed 0xb7ed, .C_J (-11)⟩,
   ⟨118, .base 0x00550023, .STORE (0, r 5, r 10, 1)⟩,
   ⟨122, .compressed 0x0505, .C_ADDI (1, r 10)⟩,
   ⟨124, .compressed 0xe8aa, .C_SDSP (10, r 10)⟩,
   ⟨126, .compressed 0x4a81, .C_LI (0, r 21)⟩,
   ⟨128, .base 0x032af463, .BTYPE (40, r 18, r 21, .BGEU)⟩,
   ⟨132, .base 0x415902b3, .RTYPE (r 21, r 18, r 5, .SUB)⟩,
   ⟨136, .compressed 0x6341, .C_LUI (16, r 6)⟩,
   ⟨138, .base 0x0062e363, .BTYPE (6, r 6, r 5, .BLTU)⟩,
   ⟨142, .compressed 0x829a, .C_MV (r 5, r 6)⟩,
   ⟨144, .base 0x015483b3, .RTYPE (r 21, r 9, r 7, .ADD)⟩,
   ⟨148, .compressed 0xec9e, .C_SDSP (11, r 7)⟩,
   ⟨150, .compressed 0xf096, .C_SDSP (12, r 5)⟩,
   ⟨152, .compressed 0x9a96, .C_ADD (r 21, r 5)⟩,
   ⟨154, .compressed 0x08a8, .C_ADDI4SPN (c 2, 22)⟩,
   ⟨156, .base 0x00898593, .ITYPE (8, r 19, r 11, .ADDI)⟩,
   ⟨160, .compressed 0x0890, .C_ADDI4SPN (c 4, 20)⟩,
   ⟨162, .base 0xaffff0ef, .JAL ((-1282), r 1)⟩,
   ⟨166, .compressed 0xbfe9, .C_J (-19)⟩,
   ⟨168, .compressed 0x62c6, .C_LDSP (10, r 5)⟩,
   ⟨170, .base 0x414282b3, .RTYPE (r 20, r 5, r 5, .SUB)⟩,
   ⟨174, .compressed 0x12a1, .C_ADDI ((-24), r 5)⟩,
   ⟨176, .compressed 0x4361, .C_LI (24, r 6)⟩,
   ⟨178, .base 0x006a3423, .STORE (8, r 6, r 20, 8)⟩,
   ⟨182, .base 0x005a3823, .STORE (16, r 5, r 20, 8)⟩,
   ⟨186, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨188, .compressed 0xa021, .C_J 4⟩,
   ⟨190, .compressed 0x4505, .C_LI (1, r 10)⟩,
   ⟨192, .compressed 0xa011, .C_J 2⟩,
   ⟨194, .compressed 0x450d, .C_LI (3, r 10)⟩,
   ⟨196, .compressed 0x6082, .C_LDSP (0, r 1)⟩,
   ⟨198, .compressed 0x64a2, .C_LDSP (1, r 9)⟩,
   ⟨200, .compressed 0x6942, .C_LDSP (2, r 18)⟩,
   ⟨202, .compressed 0x69e2, .C_LDSP (3, r 19)⟩,
   ⟨204, .compressed 0x7a02, .C_LDSP (4, r 20)⟩,
   ⟨206, .compressed 0x7aa2, .C_LDSP (5, r 21)⟩,
   ⟨208, .compressed 0x7b42, .C_LDSP (6, r 22)⟩,
   ⟨210, .compressed 0x7be2, .C_LDSP (7, r 23)⟩,
   ⟨212, .compressed 0x6c06, .C_LDSP (8, r 24)⟩,
   ⟨214, .compressed 0x6165, .C_ADDI16SP 7⟩,
   ⟨216, .compressed 0x8082, .C_JR (r 1)⟩]

theorem sites_image : sites.map (fun site => site.2.1.bytes) = Image.riscv64Instructions := by
  decide +kernel

theorem siteFits : ∀ site ∈ sites, site.1 + site.2.1.bytes.length ≤ 218 := by decide +kernel

private theorem decodeReg (word : BitVec 5) (m : RegisterMachine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pauseEnabled (m : RegisterMachine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decodedAt (m : RegisterMachine) (profile : DecodeProfile m) {site : Site} (member : site ∈ sites) :
    site.2.1.decode.run m = .ok site.2.2 m := by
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
    rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
      compressed, zicfilp, pauseEnabled, ↓reduceIte]
    try rfl

end Snappy.Compress.RISCV64
