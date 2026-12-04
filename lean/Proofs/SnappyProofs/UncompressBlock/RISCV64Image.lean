import SnappyProofs.Crc32c.RISCV64Decode
import SnappyModels.UncompressBlockRV64

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile Encoding Site)

private def r : BitVec 5 → regidx := .Regidx
private def c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .compressed 0x6110, .C_LD (0, c 2, c 4)⟩,
   ⟨2, .compressed 0x6514, .C_LD (1, c 2, c 5)⟩,
   ⟨4, .compressed 0x96b2, .C_ADD (r 13, r 12)⟩,
   ⟨6, .compressed 0x6198, .C_LD (0, c 3, c 6)⟩,
   ⟨8, .compressed 0x659c, .C_LD (1, c 3, c 7)⟩,
   ⟨10, .compressed 0x97ba, .C_ADD (r 15, r 14)⟩,
   ⟨12, .compressed 0x883a, .C_MV (r 16, r 14)⟩,
   ⟨14, .base 0x10d67a63, .BTYPE (276, r 13, r 12, .BGEU)⟩,
   ⟨18, .base 0x00064883, .LOAD (0, r 12, r 17, true, 1)⟩,
   ⟨22, .compressed 0x0605, .C_ADDI (1, r 12)⟩,
   ⟨24, .base 0x0038f293, .ITYPE (3, r 17, r 5, .ANDI)⟩,
   ⟨28, .base 0x06029163, .BTYPE (98, r 0, r 5, .BNE)⟩,
   ⟨32, .base 0x0028d313, .SHIFTIOP (2, r 17, r 6, .SRLI)⟩,
   ⟨36, .base 0x03c00393, .ITYPE (60, r 0, r 7, .ADDI)⟩,
   ⟨40, .base 0x00737463, .BTYPE (8, r 7, r 6, .BGEU)⟩,
   ⟨44, .compressed 0x0305, .C_ADDI (1, r 6)⟩,
   ⟨46, .compressed 0xa02d, .C_J (21)⟩,
   ⟨48, .base 0xfc530393, .ITYPE (-59, r 6, r 7, .ADDI)⟩,
   ⟨52, .base 0x40c68e33, .RTYPE (r 12, r 13, r 28, .SUB)⟩,
   ⟨56, .base 0x0e7e6963, .BTYPE (242, r 7, r 28, .BLTU)⟩,
   ⟨60, .compressed 0x4301, .C_LI (0, r 6)⟩,
   ⟨62, .compressed 0x4e81, .C_LI (0, r 29)⟩,
   ⟨64, .base 0x00064e03, .LOAD (0, r 12, r 28, true, 1)⟩,
   ⟨68, .compressed 0x0605, .C_ADDI (1, r 12)⟩,
   ⟨70, .base 0x01de1e33, .RTYPE (r 29, r 28, r 28, .SLL)⟩,
   ⟨74, .base 0x01c36333, .RTYPE (r 28, r 6, r 6, .OR)⟩,
   ⟨78, .compressed 0x0ea1, .C_ADDI (8, r 29)⟩,
   ⟨80, .compressed 0x13fd, .C_ADDI (-1, r 7)⟩,
   ⟨82, .base 0xfe0397e3, .BTYPE (-18, r 0, r 7, .BNE)⟩,
   ⟨86, .compressed 0x0305, .C_ADDI (1, r 6)⟩,
   ⟨88, .base 0x40c68e33, .RTYPE (r 12, r 13, r 28, .SUB)⟩,
   ⟨92, .base 0x0c6e6763, .BTYPE (206, r 6, r 28, .BLTU)⟩,
   ⟨96, .base 0x41078e33, .RTYPE (r 16, r 15, r 28, .SUB)⟩,
   ⟨100, .base 0x0c6e6363, .BTYPE (198, r 6, r 28, .BLTU)⟩,
   ⟨104, .base 0x00030a63, .BTYPE (20, r 0, r 6, .BEQ)⟩,
   ⟨108, .base 0x00064e03, .LOAD (0, r 12, r 28, true, 1)⟩,
   ⟨112, .base 0x01c80023, .STORE (0, r 28, r 16, 1)⟩,
   ⟨116, .compressed 0x0605, .C_ADDI (1, r 12)⟩,
   ⟨118, .compressed 0x0805, .C_ADDI (1, r 16)⟩,
   ⟨120, .compressed 0x137d, .C_ADDI (-1, r 6)⟩,
   ⟨122, .compressed 0xb7fd, .C_J (-9)⟩,
   ⟨124, .compressed 0xbf49, .C_J (-55)⟩,
   ⟨126, .compressed 0x4385, .C_LI (1, r 7)⟩,
   ⟨128, .base 0x02729263, .BTYPE (36, r 7, r 5, .BNE)⟩,
   ⟨132, .base 0x0ad67363, .BTYPE (166, r 13, r 12, .BGEU)⟩,
   ⟨136, .base 0x0028d313, .SHIFTIOP (2, r 17, r 6, .SRLI)⟩,
   ⟨140, .base 0x00737313, .ITYPE (7, r 6, r 6, .ANDI)⟩,
   ⟨144, .compressed 0x0311, .C_ADDI (4, r 6)⟩,
   ⟨146, .base 0x0058de13, .SHIFTIOP (5, r 17, r 28, .SRLI)⟩,
   ⟨150, .compressed 0x0e22, .C_SLLI (8, r 28)⟩,
   ⟨152, .base 0x00064e83, .LOAD (0, r 12, r 29, true, 1)⟩,
   ⟨156, .compressed 0x0605, .C_ADDI (1, r 12)⟩,
   ⟨158, .base 0x01de6e33, .RTYPE (r 29, r 28, r 28, .OR)⟩,
   ⟨162, .compressed 0xa889, .C_J (41)⟩,
   ⟨164, .base 0x0028d313, .SHIFTIOP (2, r 17, r 6, .SRLI)⟩,
   ⟨168, .compressed 0x0305, .C_ADDI (1, r 6)⟩,
   ⟨170, .base 0x40c68eb3, .RTYPE (r 12, r 13, r 29, .SUB)⟩,
   ⟨174, .compressed 0x4389, .C_LI (2, r 7)⟩,
   ⟨176, .base 0x00729d63, .BTYPE (26, r 7, r 5, .BNE)⟩,
   ⟨180, .base 0x067eeb63, .BTYPE (118, r 7, r 29, .BLTU)⟩,
   ⟨184, .base 0x00064e03, .LOAD (0, r 12, r 28, true, 1)⟩,
   ⟨188, .base 0x00164f03, .LOAD (1, r 12, r 30, true, 1)⟩,
   ⟨192, .compressed 0x0f22, .C_SLLI (8, r 30)⟩,
   ⟨194, .base 0x01ee6e33, .RTYPE (r 30, r 28, r 28, .OR)⟩,
   ⟨198, .compressed 0x0609, .C_ADDI (2, r 12)⟩,
   ⟨200, .compressed 0xa035, .C_J (22)⟩,
   ⟨202, .compressed 0x4391, .C_LI (4, r 7)⟩,
   ⟨204, .base 0x047eef63, .BTYPE (94, r 7, r 29, .BLTU)⟩,
   ⟨208, .base 0x00064e03, .LOAD (0, r 12, r 28, true, 1)⟩,
   ⟨212, .base 0x00164f03, .LOAD (1, r 12, r 30, true, 1)⟩,
   ⟨216, .compressed 0x0f22, .C_SLLI (8, r 30)⟩,
   ⟨218, .base 0x01ee6e33, .RTYPE (r 30, r 28, r 28, .OR)⟩,
   ⟨222, .base 0x00264f03, .LOAD (2, r 12, r 30, true, 1)⟩,
   ⟨226, .compressed 0x0f42, .C_SLLI (16, r 30)⟩,
   ⟨228, .base 0x01ee6e33, .RTYPE (r 30, r 28, r 28, .OR)⟩,
   ⟨232, .base 0x00364f03, .LOAD (3, r 12, r 30, true, 1)⟩,
   ⟨236, .compressed 0x0f62, .C_SLLI (24, r 30)⟩,
   ⟨238, .base 0x01ee6e33, .RTYPE (r 30, r 28, r 28, .OR)⟩,
   ⟨242, .compressed 0x0611, .C_ADDI (4, r 12)⟩,
   ⟨244, .base 0x020e0b63, .BTYPE (54, r 0, r 28, .BEQ)⟩,
   ⟨248, .base 0x40e80eb3, .RTYPE (r 14, r 16, r 29, .SUB)⟩,
   ⟨252, .base 0x03cee763, .BTYPE (46, r 28, r 29, .BLTU)⟩,
   ⟨256, .base 0x41078eb3, .RTYPE (r 16, r 15, r 29, .SUB)⟩,
   ⟨260, .base 0x026ee363, .BTYPE (38, r 6, r 29, .BLTU)⟩,
   ⟨264, .base 0x41c80eb3, .RTYPE (r 28, r 16, r 29, .SUB)⟩,
   ⟨268, .base 0x00030a63, .BTYPE (20, r 0, r 6, .BEQ)⟩,
   ⟨272, .base 0x000ecf03, .LOAD (0, r 29, r 30, true, 1)⟩,
   ⟨276, .base 0x01e80023, .STORE (0, r 30, r 16, 1)⟩,
   ⟨280, .compressed 0x0e85, .C_ADDI (1, r 29)⟩,
   ⟨282, .compressed 0x0805, .C_ADDI (1, r 16)⟩,
   ⟨284, .compressed 0x137d, .C_ADDI (-1, r 6)⟩,
   ⟨286, .compressed 0xb7fd, .C_J (-9)⟩,
   ⟨288, .compressed 0xb5fd, .C_J (-137)⟩,
   ⟨290, .base 0x00f81463, .BTYPE (8, r 15, r 16, .BNE)⟩,
   ⟨294, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨296, .compressed 0x8082, .C_JR (r 1)⟩,
   ⟨298, .compressed 0x4509, .C_LI (2, r 10)⟩,
   ⟨300, .compressed 0x8082, .C_JR (r 1)⟩]

theorem sites_image : sites.map (fun site => site.2.1.bytes) = Image.riscv64Instructions := by
  decide +kernel

theorem siteFits : ∀ site ∈ sites, site.1 + site.2.1.bytes.length ≤ 302 := by decide +kernel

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
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
      compressed, zicfilp, pauseEnabled, ↓reduceIte]
    try rfl

end Snappy.UncompressBlock.RISCV64
