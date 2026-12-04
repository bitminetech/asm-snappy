import SnappyModels.CompressBlockRISCV
import SnappyProofs.Crc32c.RISCV64Decode

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile Encoding Site)

private def r : BitVec 5 → regidx := .Regidx
private def c : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 1000000
set_option maxHeartbeats 80000000

private theorem run_decode_register (word : BitVec 5) (m : RegisterMachine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem run_pause (m : RegisterMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem run_m_extension (m : RegisterMachine) (profile : DecodeProfile m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_bind, run_pure]
  rw [run_readRegister m .misa _ profile.misaValue]
  rfl

private theorem run_zmmul_extension (m : RegisterMachine) (profile : DecodeProfile m) :
    (currentlyEnabled .Ext_Zmmul).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_bind, run_pure]
  rw [run_readRegister m .misa _ profile.misaValue]
  rfl

private def sites0 : List Site := [
  ⟨0, .compressed 0x711d, .C_ADDI16SP (-6)⟩,
  ⟨2, .compressed 0xe026, .C_SDSP (0, r 9)⟩,
  ⟨4, .compressed 0xe44a, .C_SDSP (1, r 18)⟩,
  ⟨6, .compressed 0xe84e, .C_SDSP (2, r 19)⟩,
  ⟨8, .compressed 0xec52, .C_SDSP (3, r 20)⟩,
  ⟨10, .compressed 0xf056, .C_SDSP (4, r 21)⟩,
  ⟨12, .compressed 0xf45a, .C_SDSP (5, r 22)⟩,
  ⟨14, .compressed 0xf85e, .C_SDSP (6, r 23)⟩,
  ⟨16, .compressed 0xfc62, .C_SDSP (7, r 24)⟩,
  ⟨18, .compressed 0xe0e6, .C_SDSP (8, r 25)⟩,
  ⟨20, .compressed 0xe4ea, .C_SDSP (9, r 26)⟩,
  ⟨22, .compressed 0xe8ee, .C_SDSP (10, r 27)⟩,
  ⟨24, .compressed 0x6104, .C_LD (0, c 2, c 1)⟩,
  ⟨26, .base 0x00853903, .LOAD (8, r 10, r 18, false, 8)⟩,
  ⟨30, .compressed 0x89ae, .C_MV (r 19, r 11)⟩,
  ⟨32, .compressed 0x8a32, .C_MV (r 20, r 12)⟩,
  ⟨34, .base 0x00063a83, .LOAD (0, r 12, r 21, false, 8)⟩,
  ⟨38, .compressed 0x42c5, .C_LI (17, r 5)⟩,
  ⟨40, .base 0x36596763, .BTYPE (878, r 5, r 18, .BLTU)⟩,
  ⟨44, .compressed 0x4b61, .C_LI (24, r 22)⟩,
  ⟨46, .base 0x10000393, .ITYPE (256, r 0, r 7, .ADDI)⟩,
  ⟨50, .compressed 0x6291, .C_LUI (4, r 5)⟩,
  ⟨52, .base 0x0053f763, .BTYPE (14, r 5, r 7, .BGEU)⟩,
  ⟨56, .base 0x0123f563, .BTYPE (10, r 18, r 7, .BGEU)⟩,
  ⟨60, .compressed 0x0386, .C_SLLI (1, r 7)⟩,
  ⟨62, .compressed 0x1b7d, .C_ADDI ((-1), r 22)⟩,
  ⟨64, .compressed 0xbfcd, .C_J (-7)⟩,
  ⟨66, .compressed 0x0386, .C_SLLI (1, r 7)⟩,
  ⟨68, .compressed 0x93ce, .C_ADD (r 7, r 19)⟩,
  ⟨70, .compressed 0x82ce, .C_MV (r 5, r 19)⟩,
  ⟨72, .base 0x0002b023, .STORE (0, r 0, r 5, 8)⟩,
  ⟨76, .compressed 0x02a1, .C_ADDI (8, r 5)⟩
]

set_option linter.unusedSimpArgs false in
private theorem decode_sites0 (m : RegisterMachine) (profile : DecodeProfile m)
    {site : Site} (member : site ∈ sites0) :
    site.encoding.decode.run m = .ok site.instruction m := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have zicfilp := zicfilp_disabled_in_machine m profile.privilege profile.security
  have multiply := run_m_extension m profile
  have zmultiply := run_zmmul_extension m profile
  simp only [sites0, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, zicfilp, run_pause, multiply, zmultiply, ↓reduceIte]
    try rfl

private def sites1 : List Site := [
  ⟨78, .base 0xfe72ede3, .BTYPE ((-6), r 7, r 5, .BLTU)⟩,
  ⟨82, .base 0x1e35adb7, .UTYPE (123738, r 27, .LUI)⟩,
  ⟨86, .base 0x7bdd8d93, .ITYPE (1981, r 27, r 27, .ADDI)⟩,
  ⟨90, .base 0xff190b93, .ITYPE ((-15), r 18, r 23, .ADDI)⟩,
  ⟨94, .compressed 0x4c01, .C_LI (0, r 24)⟩,
  ⟨96, .compressed 0x4c85, .C_LI (1, r 25)⟩,
  ⟨98, .base 0x019482b3, .RTYPE (r 25, r 9, r 5, .ADD)⟩,
  ⟨102, .base 0x0002c383, .LOAD (0, r 5, r 7, true, 1)⟩,
  ⟨106, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩,
  ⟨110, .compressed 0x0322, .C_SLLI (8, r 6)⟩,
  ⟨112, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩,
  ⟨116, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩,
  ⟨120, .compressed 0x0342, .C_SLLI (16, r 6)⟩,
  ⟨122, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩,
  ⟨126, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩,
  ⟨130, .compressed 0x0362, .C_SLLI (24, r 6)⟩,
  ⟨132, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩,
  ⟨136, .base 0x03b38d3b, .MULW (r 27, r 7, r 26)⟩,
  ⟨140, .base 0x016d5d3b, .RTYPEW (r 22, r 26, r 26, .SRLW)⟩,
  ⟨144, .base 0x02000693, .ITYPE (32, r 0, r 13, .ADDI)⟩,
  ⟨148, .compressed 0x8766, .C_MV (r 14, r 25)⟩,
  ⟨150, .compressed 0x8cba, .C_MV (r 25, r 14)⟩,
  ⟨152, .base 0x0056d393, .SHIFTIOP (5, r 13, r 7, .SRLI)⟩,
  ⟨156, .base 0x007c8733, .RTYPE (r 7, r 25, r 14, .ADD)⟩,
  ⟨160, .compressed 0x969e, .C_ADD (r 13, r 7)⟩,
  ⟨162, .base 0x28ebe563, .BTYPE (650, r 14, r 23, .BLTU)⟩,
  ⟨166, .base 0x001d1393, .SHIFTIOP (1, r 26, r 7, .SLLI)⟩,
  ⟨170, .compressed 0x93ce, .C_ADD (r 7, r 19)⟩,
  ⟨172, .base 0x0003d783, .LOAD (0, r 7, r 15, true, 2)⟩,
  ⟨176, .base 0x01939023, .STORE (0, r 25, r 7, 2)⟩,
  ⟨180, .base 0x00e482b3, .RTYPE (r 14, r 9, r 5, .ADD)⟩,
  ⟨184, .base 0x0002c383, .LOAD (0, r 5, r 7, true, 1)⟩
]

set_option linter.unusedSimpArgs false in
private theorem decode_sites1 (m : RegisterMachine) (profile : DecodeProfile m)
    {site : Site} (member : site ∈ sites1) :
    site.encoding.decode.run m = .ok site.instruction m := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have zicfilp := zicfilp_disabled_in_machine m profile.privilege profile.security
  have multiply := run_m_extension m profile
  have zmultiply := run_zmmul_extension m profile
  simp only [sites1, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, zicfilp, run_pause, multiply, zmultiply, ↓reduceIte]
    try rfl

private def sites2 : List Site := [
  ⟨188, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩,
  ⟨192, .compressed 0x0322, .C_SLLI (8, r 6)⟩,
  ⟨194, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩,
  ⟨198, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩,
  ⟨202, .compressed 0x0342, .C_SLLI (16, r 6)⟩,
  ⟨204, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩,
  ⟨208, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩,
  ⟨212, .compressed 0x0362, .C_SLLI (24, r 6)⟩,
  ⟨214, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩,
  ⟨218, .base 0x03b38d3b, .MULW (r 27, r 7, r 26)⟩,
  ⟨222, .base 0x016d5d3b, .RTYPEW (r 22, r 26, r 26, .SRLW)⟩,
  ⟨226, .base 0x019482b3, .RTYPE (r 25, r 9, r 5, .ADD)⟩,
  ⟨230, .base 0x0002c383, .LOAD (0, r 5, r 7, true, 1)⟩,
  ⟨234, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩,
  ⟨238, .compressed 0x0322, .C_SLLI (8, r 6)⟩,
  ⟨240, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩,
  ⟨244, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩,
  ⟨248, .compressed 0x0342, .C_SLLI (16, r 6)⟩,
  ⟨250, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩,
  ⟨254, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩,
  ⟨258, .compressed 0x0362, .C_SLLI (24, r 6)⟩,
  ⟨260, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩,
  ⟨264, .base 0x00f482b3, .RTYPE (r 15, r 9, r 5, .ADD)⟩,
  ⟨268, .base 0x0002ce03, .LOAD (0, r 5, r 28, true, 1)⟩,
  ⟨272, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩,
  ⟨276, .compressed 0x0322, .C_SLLI (8, r 6)⟩,
  ⟨278, .base 0x006e6e33, .RTYPE (r 6, r 28, r 28, .OR)⟩,
  ⟨282, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩,
  ⟨286, .compressed 0x0342, .C_SLLI (16, r 6)⟩,
  ⟨288, .base 0x006e6e33, .RTYPE (r 6, r 28, r 28, .OR)⟩,
  ⟨292, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩,
  ⟨296, .compressed 0x0362, .C_SLLI (24, r 6)⟩
]

set_option linter.unusedSimpArgs false in
private theorem decode_sites2 (m : RegisterMachine) (profile : DecodeProfile m)
    {site : Site} (member : site ∈ sites2) :
    site.encoding.decode.run m = .ok site.instruction m := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have zicfilp := zicfilp_disabled_in_machine m profile.privilege profile.security
  have multiply := run_m_extension m profile
  have zmultiply := run_zmmul_extension m profile
  simp only [sites2, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, zicfilp, run_pause, multiply, zmultiply, ↓reduceIte]
    try rfl

private def sites3 : List Site := [
  ⟨298, .base 0x006e6e33, .RTYPE (r 6, r 28, r 28, .OR)⟩,
  ⟨302, .base 0xf7c394e3, .BTYPE ((-152), r 28, r 7, .BNE)⟩,
  ⟨306, .base 0x418c82b3, .RTYPE (r 24, r 25, r 5, .SUB)⟩,
  ⟨310, .compressed 0x12fd, .C_ADDI ((-1), r 5)⟩,
  ⟨312, .base 0x03c00313, .ITYPE (60, r 0, r 6, .ADDI)⟩,
  ⟨316, .base 0x0062f863, .BTYPE (16, r 6, r 5, .BGEU)⟩,
  ⟨320, .base 0x00229313, .SHIFTIOP (2, r 5, r 6, .SLLI)⟩,
  ⟨324, .base 0x006a8023, .STORE (0, r 6, r 21, 1)⟩,
  ⟨328, .compressed 0x0a85, .C_ADDI (1, r 21)⟩,
  ⟨330, .compressed 0xa805, .C_J 24⟩,
  ⟨332, .base 0x10000313, .ITYPE (256, r 0, r 6, .ADDI)⟩,
  ⟨336, .base 0x0062fa63, .BTYPE (20, r 6, r 5, .BGEU)⟩,
  ⟨340, .base 0x0f000313, .ITYPE (240, r 0, r 6, .ADDI)⟩,
  ⟨344, .base 0x006a8023, .STORE (0, r 6, r 21, 1)⟩,
  ⟨348, .base 0x005a80a3, .STORE (1, r 5, r 21, 1)⟩,
  ⟨352, .compressed 0x0a89, .C_ADDI (2, r 21)⟩,
  ⟨354, .compressed 0xa821, .C_J 12⟩,
  ⟨356, .base 0x0f400313, .ITYPE (244, r 0, r 6, .ADDI)⟩,
  ⟨360, .base 0x006a8023, .STORE (0, r 6, r 21, 1)⟩,
  ⟨364, .base 0x005a80a3, .STORE (1, r 5, r 21, 1)⟩,
  ⟨368, .base 0x0082d313, .SHIFTIOP (8, r 5, r 6, .SRLI)⟩,
  ⟨372, .base 0x006a8123, .STORE (2, r 6, r 21, 1)⟩,
  ⟨376, .compressed 0x0a8d, .C_ADDI (3, r 21)⟩,
  ⟨378, .compressed 0x0285, .C_ADDI (1, r 5)⟩,
  ⟨380, .base 0x01848333, .RTYPE (r 24, r 9, r 6, .ADD)⟩,
  ⟨384, .base 0x00028a63, .BTYPE (20, r 0, r 5, .BEQ)⟩,
  ⟨388, .base 0x00034383, .LOAD (0, r 6, r 7, true, 1)⟩,
  ⟨392, .base 0x007a8023, .STORE (0, r 7, r 21, 1)⟩,
  ⟨396, .compressed 0x0305, .C_ADDI (1, r 6)⟩,
  ⟨398, .compressed 0x0a85, .C_ADDI (1, r 21)⟩,
  ⟨400, .compressed 0x12fd, .C_ADDI ((-1), r 5)⟩,
  ⟨402, .compressed 0xb7fd, .C_J (-9)⟩
]

set_option linter.unusedSimpArgs false in
private theorem decode_sites3 (m : RegisterMachine) (profile : DecodeProfile m)
    {site : Site} (member : site ∈ sites3) :
    site.encoding.decode.run m = .ok site.instruction m := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have zicfilp := zicfilp_disabled_in_machine m profile.privilege profile.security
  have multiply := run_m_extension m profile
  have zmultiply := run_zmmul_extension m profile
  simp only [sites3, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, zicfilp, run_pause, multiply, zmultiply, ↓reduceIte]
    try rfl

private def sites4 : List Site := [
  ⟨404, .compressed 0x8866, .C_MV (r 16, r 25)⟩,
  ⟨406, .compressed 0x0c91, .C_ADDI (4, r 25)⟩,
  ⟨408, .base 0x00478f13, .ITYPE (4, r 15, r 30, .ADDI)⟩,
  ⟨412, .base 0x012cff63, .BTYPE (30, r 18, r 25, .BGEU)⟩,
  ⟨416, .base 0x01e482b3, .RTYPE (r 30, r 9, r 5, .ADD)⟩,
  ⟨420, .base 0x0002c303, .LOAD (0, r 5, r 6, true, 1)⟩,
  ⟨424, .base 0x019482b3, .RTYPE (r 25, r 9, r 5, .ADD)⟩,
  ⟨428, .base 0x0002c383, .LOAD (0, r 5, r 7, true, 1)⟩,
  ⟨432, .base 0x00731563, .BTYPE (10, r 7, r 6, .BNE)⟩,
  ⟨436, .compressed 0x0f05, .C_ADDI (1, r 30)⟩,
  ⟨438, .compressed 0x0c85, .C_ADDI (1, r 25)⟩,
  ⟨440, .compressed 0xb7d5, .C_J (-14)⟩,
  ⟨442, .base 0x40f80e33, .RTYPE (r 15, r 16, r 28, .SUB)⟩,
  ⟨446, .base 0x410c8eb3, .RTYPE (r 16, r 25, r 29, .SUB)⟩,
  ⟨450, .base 0x04400293, .ITYPE (68, r 0, r 5, .ADDI)⟩,
  ⟨454, .base 0x025ee063, .BTYPE (32, r 5, r 29, .BLTU)⟩,
  ⟨458, .base 0x0fe00293, .ITYPE (254, r 0, r 5, .ADDI)⟩,
  ⟨462, .base 0x005a8023, .STORE (0, r 5, r 21, 1)⟩,
  ⟨466, .base 0x01ca80a3, .STORE (1, r 28, r 21, 1)⟩,
  ⟨470, .base 0x008e5293, .SHIFTIOP (8, r 28, r 5, .SRLI)⟩,
  ⟨474, .base 0x005a8123, .STORE (2, r 5, r 21, 1)⟩,
  ⟨478, .compressed 0x0a8d, .C_ADDI (3, r 21)⟩,
  ⟨480, .base 0xfc0e8e93, .ITYPE ((-64), r 29, r 29, .ADDI)⟩,
  ⟨484, .compressed 0xbff9, .C_J (-17)⟩,
  ⟨486, .base 0x04000293, .ITYPE (64, r 0, r 5, .ADDI)⟩,
  ⟨490, .base 0x01d2ff63, .BTYPE (30, r 29, r 5, .BGEU)⟩,
  ⟨494, .base 0x0ee00293, .ITYPE (238, r 0, r 5, .ADDI)⟩,
  ⟨498, .base 0x005a8023, .STORE (0, r 5, r 21, 1)⟩,
  ⟨502, .base 0x01ca80a3, .STORE (1, r 28, r 21, 1)⟩,
  ⟨506, .base 0x008e5293, .SHIFTIOP (8, r 28, r 5, .SRLI)⟩,
  ⟨510, .base 0x005a8123, .STORE (2, r 5, r 21, 1)⟩,
  ⟨514, .compressed 0x0a8d, .C_ADDI (3, r 21)⟩
]

set_option linter.unusedSimpArgs false in
private theorem decode_sites4 (m : RegisterMachine) (profile : DecodeProfile m)
    {site : Site} (member : site ∈ sites4) :
    site.encoding.decode.run m = .ok site.instruction m := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have zicfilp := zicfilp_disabled_in_machine m profile.privilege profile.security
  have multiply := run_m_extension m profile
  have zmultiply := run_zmmul_extension m profile
  simp only [sites4, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, zicfilp, run_pause, multiply, zmultiply, ↓reduceIte]
    try rfl

private def sites5 : List Site := [
  ⟨516, .base 0xfc4e8e93, .ITYPE ((-60), r 29, r 29, .ADDI)⟩,
  ⟨520, .compressed 0x42b1, .C_LI (12, r 5)⟩,
  ⟨522, .base 0x025ef663, .BTYPE (44, r 5, r 29, .BGEU)⟩,
  ⟨526, .compressed 0x4285, .C_LI (1, r 5)⟩,
  ⟨528, .compressed 0x02ae, .C_SLLI (11, r 5)⟩,
  ⟨530, .base 0x025e7263, .BTYPE (36, r 5, r 28, .BGEU)⟩,
  ⟨534, .base 0x008e5293, .SHIFTIOP (8, r 28, r 5, .SRLI)⟩,
  ⟨538, .compressed 0x0296, .C_SLLI (5, r 5)⟩,
  ⟨540, .base 0xffce8313, .ITYPE ((-4), r 29, r 6, .ADDI)⟩,
  ⟨544, .compressed 0x030a, .C_SLLI (2, r 6)⟩,
  ⟨546, .base 0x0062e2b3, .RTYPE (r 6, r 5, r 5, .OR)⟩,
  ⟨550, .base 0x0012e293, .ITYPE (1, r 5, r 5, .ORI)⟩,
  ⟨554, .base 0x005a8023, .STORE (0, r 5, r 21, 1)⟩,
  ⟨558, .base 0x01ca80a3, .STORE (1, r 28, r 21, 1)⟩,
  ⟨562, .compressed 0x0a89, .C_ADDI (2, r 21)⟩,
  ⟨564, .compressed 0xa839, .C_J 15⟩,
  ⟨566, .base 0xfffe8313, .ITYPE ((-1), r 29, r 6, .ADDI)⟩,
  ⟨570, .compressed 0x030a, .C_SLLI (2, r 6)⟩,
  ⟨572, .base 0x00236313, .ITYPE (2, r 6, r 6, .ORI)⟩,
  ⟨576, .base 0x006a8023, .STORE (0, r 6, r 21, 1)⟩,
  ⟨580, .base 0x01ca80a3, .STORE (1, r 28, r 21, 1)⟩,
  ⟨584, .base 0x008e5293, .SHIFTIOP (8, r 28, r 5, .SRLI)⟩,
  ⟨588, .base 0x005a8123, .STORE (2, r 5, r 21, 1)⟩,
  ⟨592, .compressed 0x0a8d, .C_ADDI (3, r 21)⟩,
  ⟨594, .compressed 0x8c66, .C_MV (r 24, r 25)⟩,
  ⟨596, .base 0x0d7cfc63, .BTYPE (216, r 23, r 25, .BGEU)⟩,
  ⟨600, .base 0xfffc8893, .ITYPE ((-1), r 25, r 17, .ADDI)⟩,
  ⟨604, .base 0x011482b3, .RTYPE (r 17, r 9, r 5, .ADD)⟩,
  ⟨608, .base 0x0002c383, .LOAD (0, r 5, r 7, true, 1)⟩,
  ⟨612, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩,
  ⟨616, .compressed 0x0322, .C_SLLI (8, r 6)⟩,
  ⟨618, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩
]

set_option linter.unusedSimpArgs false in
private theorem decode_sites5 (m : RegisterMachine) (profile : DecodeProfile m)
    {site : Site} (member : site ∈ sites5) :
    site.encoding.decode.run m = .ok site.instruction m := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have zicfilp := zicfilp_disabled_in_machine m profile.privilege profile.security
  have multiply := run_m_extension m profile
  have zmultiply := run_zmmul_extension m profile
  simp only [sites5, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, zicfilp, run_pause, multiply, zmultiply, ↓reduceIte]
    try rfl

private def sites6 : List Site := [
  ⟨622, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩,
  ⟨626, .compressed 0x0342, .C_SLLI (16, r 6)⟩,
  ⟨628, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩,
  ⟨632, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩,
  ⟨636, .compressed 0x0362, .C_SLLI (24, r 6)⟩,
  ⟨638, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩,
  ⟨642, .base 0x03b383bb, .MULW (r 27, r 7, r 7)⟩,
  ⟨646, .base 0x0163d3bb, .RTYPEW (r 22, r 7, r 7, .SRLW)⟩,
  ⟨650, .compressed 0x0386, .C_SLLI (1, r 7)⟩,
  ⟨652, .compressed 0x93ce, .C_ADD (r 7, r 19)⟩,
  ⟨654, .base 0x01139023, .STORE (0, r 17, r 7, 2)⟩,
  ⟨658, .base 0x019482b3, .RTYPE (r 25, r 9, r 5, .ADD)⟩,
  ⟨662, .base 0x0002cf83, .LOAD (0, r 5, r 31, true, 1)⟩,
  ⟨666, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩,
  ⟨670, .compressed 0x0322, .C_SLLI (8, r 6)⟩,
  ⟨672, .base 0x006fefb3, .RTYPE (r 6, r 31, r 31, .OR)⟩,
  ⟨676, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩,
  ⟨680, .compressed 0x0342, .C_SLLI (16, r 6)⟩,
  ⟨682, .base 0x006fefb3, .RTYPE (r 6, r 31, r 31, .OR)⟩,
  ⟨686, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩,
  ⟨690, .compressed 0x0362, .C_SLLI (24, r 6)⟩,
  ⟨692, .base 0x006fefb3, .RTYPE (r 6, r 31, r 31, .OR)⟩,
  ⟨696, .base 0x03bf83bb, .MULW (r 27, r 31, r 7)⟩,
  ⟨700, .base 0x0163d3bb, .RTYPEW (r 22, r 7, r 7, .SRLW)⟩,
  ⟨704, .compressed 0x0386, .C_SLLI (1, r 7)⟩,
  ⟨706, .compressed 0x93ce, .C_ADD (r 7, r 19)⟩,
  ⟨708, .base 0x0003d783, .LOAD (0, r 7, r 15, true, 2)⟩,
  ⟨712, .base 0x01939023, .STORE (0, r 25, r 7, 2)⟩,
  ⟨716, .base 0x00f482b3, .RTYPE (r 15, r 9, r 5, .ADD)⟩,
  ⟨720, .base 0x0002ce03, .LOAD (0, r 5, r 28, true, 1)⟩,
  ⟨724, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩,
  ⟨728, .compressed 0x0322, .C_SLLI (8, r 6)⟩
]

set_option linter.unusedSimpArgs false in
private theorem decode_sites6 (m : RegisterMachine) (profile : DecodeProfile m)
    {site : Site} (member : site ∈ sites6) :
    site.encoding.decode.run m = .ok site.instruction m := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have zicfilp := zicfilp_disabled_in_machine m profile.privilege profile.security
  have multiply := run_m_extension m profile
  have zmultiply := run_zmmul_extension m profile
  simp only [sites6, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, zicfilp, run_pause, multiply, zmultiply, ↓reduceIte]
    try rfl

private def sites7 : List Site := [
  ⟨730, .base 0x006e6e33, .RTYPE (r 6, r 28, r 28, .OR)⟩,
  ⟨734, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩,
  ⟨738, .compressed 0x0342, .C_SLLI (16, r 6)⟩,
  ⟨740, .base 0x006e6e33, .RTYPE (r 6, r 28, r 28, .OR)⟩,
  ⟨744, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩,
  ⟨748, .compressed 0x0362, .C_SLLI (24, r 6)⟩,
  ⟨750, .base 0x006e6e33, .RTYPE (r 6, r 28, r 28, .OR)⟩,
  ⟨754, .base 0xebcf81e3, .BTYPE ((-350), r 28, r 31, .BEQ)⟩,
  ⟨758, .base 0x001c8893, .ITYPE (1, r 25, r 17, .ADDI)⟩,
  ⟨762, .base 0x011482b3, .RTYPE (r 17, r 9, r 5, .ADD)⟩,
  ⟨766, .base 0x0002c383, .LOAD (0, r 5, r 7, true, 1)⟩,
  ⟨770, .base 0x0012c303, .LOAD (1, r 5, r 6, true, 1)⟩,
  ⟨774, .compressed 0x0322, .C_SLLI (8, r 6)⟩,
  ⟨776, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩,
  ⟨780, .base 0x0022c303, .LOAD (2, r 5, r 6, true, 1)⟩,
  ⟨784, .compressed 0x0342, .C_SLLI (16, r 6)⟩,
  ⟨786, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩,
  ⟨790, .base 0x0032c303, .LOAD (3, r 5, r 6, true, 1)⟩,
  ⟨794, .compressed 0x0362, .C_SLLI (24, r 6)⟩,
  ⟨796, .base 0x0063e3b3, .RTYPE (r 6, r 7, r 7, .OR)⟩,
  ⟨800, .base 0x03b38d3b, .MULW (r 27, r 7, r 26)⟩,
  ⟨804, .base 0x016d5d3b, .RTYPEW (r 22, r 26, r 26, .SRLW)⟩,
  ⟨808, .compressed 0x0c85, .C_ADDI (1, r 25)⟩,
  ⟨810, .compressed 0xb39d, .C_J (-333)⟩,
  ⟨812, .compressed 0x8cca, .C_MV (r 25, r 18)⟩,
  ⟨814, .base 0x0d2c7963, .BTYPE (210, r 18, r 24, .BGEU)⟩,
  ⟨818, .base 0x418c82b3, .RTYPE (r 24, r 25, r 5, .SUB)⟩,
  ⟨822, .compressed 0x12fd, .C_ADDI ((-1), r 5)⟩,
  ⟨824, .base 0x03c00313, .ITYPE (60, r 0, r 6, .ADDI)⟩,
  ⟨828, .base 0x0062f863, .BTYPE (16, r 6, r 5, .BGEU)⟩,
  ⟨832, .base 0x00229313, .SHIFTIOP (2, r 5, r 6, .SLLI)⟩,
  ⟨836, .base 0x006a8023, .STORE (0, r 6, r 21, 1)⟩
]

set_option linter.unusedSimpArgs false in
private theorem decode_sites7 (m : RegisterMachine) (profile : DecodeProfile m)
    {site : Site} (member : site ∈ sites7) :
    site.encoding.decode.run m = .ok site.instruction m := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have zicfilp := zicfilp_disabled_in_machine m profile.privilege profile.security
  have multiply := run_m_extension m profile
  have zmultiply := run_zmmul_extension m profile
  simp only [sites7, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, zicfilp, run_pause, multiply, zmultiply, ↓reduceIte]
    try rfl

private def sites8 : List Site := [
  ⟨840, .compressed 0x0a85, .C_ADDI (1, r 21)⟩,
  ⟨842, .compressed 0xa805, .C_J 24⟩,
  ⟨844, .base 0x10000313, .ITYPE (256, r 0, r 6, .ADDI)⟩,
  ⟨848, .base 0x0062fa63, .BTYPE (20, r 6, r 5, .BGEU)⟩,
  ⟨852, .base 0x0f000313, .ITYPE (240, r 0, r 6, .ADDI)⟩,
  ⟨856, .base 0x006a8023, .STORE (0, r 6, r 21, 1)⟩,
  ⟨860, .base 0x005a80a3, .STORE (1, r 5, r 21, 1)⟩,
  ⟨864, .compressed 0x0a89, .C_ADDI (2, r 21)⟩,
  ⟨866, .compressed 0xa821, .C_J 12⟩,
  ⟨868, .base 0x0f400313, .ITYPE (244, r 0, r 6, .ADDI)⟩,
  ⟨872, .base 0x006a8023, .STORE (0, r 6, r 21, 1)⟩,
  ⟨876, .base 0x005a80a3, .STORE (1, r 5, r 21, 1)⟩,
  ⟨880, .base 0x0082d313, .SHIFTIOP (8, r 5, r 6, .SRLI)⟩,
  ⟨884, .base 0x006a8123, .STORE (2, r 6, r 21, 1)⟩,
  ⟨888, .compressed 0x0a8d, .C_ADDI (3, r 21)⟩,
  ⟨890, .compressed 0x0285, .C_ADDI (1, r 5)⟩,
  ⟨892, .base 0x01848333, .RTYPE (r 24, r 9, r 6, .ADD)⟩,
  ⟨896, .base 0x00028a63, .BTYPE (20, r 0, r 5, .BEQ)⟩,
  ⟨900, .base 0x00034383, .LOAD (0, r 6, r 7, true, 1)⟩,
  ⟨904, .base 0x007a8023, .STORE (0, r 7, r 21, 1)⟩,
  ⟨908, .compressed 0x0305, .C_ADDI (1, r 6)⟩,
  ⟨910, .compressed 0x0a85, .C_ADDI (1, r 21)⟩,
  ⟨912, .compressed 0x12fd, .C_ADDI ((-1), r 5)⟩,
  ⟨914, .compressed 0xb7fd, .C_J (-9)⟩,
  ⟨916, .compressed 0xa0b5, .C_J 54⟩,
  ⟨918, .base 0x06090563, .BTYPE (106, r 0, r 18, .BEQ)⟩,
  ⟨922, .compressed 0x4c01, .C_LI (0, r 24)⟩,
  ⟨924, .compressed 0x8cca, .C_MV (r 25, r 18)⟩,
  ⟨926, .base 0x418c82b3, .RTYPE (r 24, r 25, r 5, .SUB)⟩,
  ⟨930, .compressed 0x12fd, .C_ADDI ((-1), r 5)⟩,
  ⟨932, .base 0x03c00313, .ITYPE (60, r 0, r 6, .ADDI)⟩,
  ⟨936, .base 0x0062f863, .BTYPE (16, r 6, r 5, .BGEU)⟩
]

set_option linter.unusedSimpArgs false in
private theorem decode_sites8 (m : RegisterMachine) (profile : DecodeProfile m)
    {site : Site} (member : site ∈ sites8) :
    site.encoding.decode.run m = .ok site.instruction m := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have zicfilp := zicfilp_disabled_in_machine m profile.privilege profile.security
  have multiply := run_m_extension m profile
  have zmultiply := run_zmmul_extension m profile
  simp only [sites8, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, zicfilp, run_pause, multiply, zmultiply, ↓reduceIte]
    try rfl

private def sites9 : List Site := [
  ⟨940, .base 0x00229313, .SHIFTIOP (2, r 5, r 6, .SLLI)⟩,
  ⟨944, .base 0x006a8023, .STORE (0, r 6, r 21, 1)⟩,
  ⟨948, .compressed 0x0a85, .C_ADDI (1, r 21)⟩,
  ⟨950, .compressed 0xa805, .C_J 24⟩,
  ⟨952, .base 0x10000313, .ITYPE (256, r 0, r 6, .ADDI)⟩,
  ⟨956, .base 0x0062fa63, .BTYPE (20, r 6, r 5, .BGEU)⟩,
  ⟨960, .base 0x0f000313, .ITYPE (240, r 0, r 6, .ADDI)⟩,
  ⟨964, .base 0x006a8023, .STORE (0, r 6, r 21, 1)⟩,
  ⟨968, .base 0x005a80a3, .STORE (1, r 5, r 21, 1)⟩,
  ⟨972, .compressed 0x0a89, .C_ADDI (2, r 21)⟩,
  ⟨974, .compressed 0xa821, .C_J 12⟩,
  ⟨976, .base 0x0f400313, .ITYPE (244, r 0, r 6, .ADDI)⟩,
  ⟨980, .base 0x006a8023, .STORE (0, r 6, r 21, 1)⟩,
  ⟨984, .base 0x005a80a3, .STORE (1, r 5, r 21, 1)⟩,
  ⟨988, .base 0x0082d313, .SHIFTIOP (8, r 5, r 6, .SRLI)⟩,
  ⟨992, .base 0x006a8123, .STORE (2, r 6, r 21, 1)⟩,
  ⟨996, .compressed 0x0a8d, .C_ADDI (3, r 21)⟩,
  ⟨998, .compressed 0x0285, .C_ADDI (1, r 5)⟩,
  ⟨1000, .base 0x01848333, .RTYPE (r 24, r 9, r 6, .ADD)⟩,
  ⟨1004, .base 0x00028a63, .BTYPE (20, r 0, r 5, .BEQ)⟩,
  ⟨1008, .base 0x00034383, .LOAD (0, r 6, r 7, true, 1)⟩,
  ⟨1012, .base 0x007a8023, .STORE (0, r 7, r 21, 1)⟩,
  ⟨1016, .compressed 0x0305, .C_ADDI (1, r 6)⟩,
  ⟨1018, .compressed 0x0a85, .C_ADDI (1, r 21)⟩,
  ⟨1020, .compressed 0x12fd, .C_ADDI ((-1), r 5)⟩,
  ⟨1022, .compressed 0xb7fd, .C_J (-9)⟩,
  ⟨1024, .base 0x015a3023, .STORE (0, r 21, r 20, 8)⟩,
  ⟨1028, .compressed 0x4501, .C_LI (0, r 10)⟩,
  ⟨1030, .compressed 0x6482, .C_LDSP (0, r 9)⟩,
  ⟨1032, .compressed 0x6922, .C_LDSP (1, r 18)⟩,
  ⟨1034, .compressed 0x69c2, .C_LDSP (2, r 19)⟩,
  ⟨1036, .compressed 0x6a62, .C_LDSP (3, r 20)⟩
]

set_option linter.unusedSimpArgs false in
private theorem decode_sites9 (m : RegisterMachine) (profile : DecodeProfile m)
    {site : Site} (member : site ∈ sites9) :
    site.encoding.decode.run m = .ok site.instruction m := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have zicfilp := zicfilp_disabled_in_machine m profile.privilege profile.security
  have multiply := run_m_extension m profile
  have zmultiply := run_zmmul_extension m profile
  simp only [sites9, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, zicfilp, run_pause, multiply, zmultiply, ↓reduceIte]
    try rfl

private def sites10 : List Site := [
  ⟨1038, .compressed 0x7a82, .C_LDSP (4, r 21)⟩,
  ⟨1040, .compressed 0x7b22, .C_LDSP (5, r 22)⟩,
  ⟨1042, .compressed 0x7bc2, .C_LDSP (6, r 23)⟩,
  ⟨1044, .compressed 0x7c62, .C_LDSP (7, r 24)⟩,
  ⟨1046, .compressed 0x6c86, .C_LDSP (8, r 25)⟩,
  ⟨1048, .compressed 0x6d26, .C_LDSP (9, r 26)⟩,
  ⟨1050, .compressed 0x6dc6, .C_LDSP (10, r 27)⟩,
  ⟨1052, .compressed 0x6125, .C_ADDI16SP 6⟩,
  ⟨1054, .compressed 0x8082, .C_JR (r 1)⟩
]

set_option linter.unusedSimpArgs false in
private theorem decode_sites10 (m : RegisterMachine) (profile : DecodeProfile m)
    {site : Site} (member : site ∈ sites10) :
    site.encoding.decode.run m = .ok site.instruction m := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have zicfilp := zicfilp_disabled_in_machine m profile.privilege profile.security
  have multiply := run_m_extension m profile
  have zmultiply := run_zmmul_extension m profile
  simp only [sites10, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, zicfilp, run_pause, multiply, zmultiply, ↓reduceIte]
    try rfl

/-- Independently reviewed boundary, instruction width, operands, and branch
displacements for every instruction of the linked raw compressor. -/
def sites : List Site :=
  sites0 ++ sites1 ++ sites2 ++ sites3 ++ sites4 ++ sites5 ++ sites6 ++ sites7 ++ sites8 ++ sites9 ++ sites10

theorem sites_image :
    sites.map (fun site => site.encoding.bytes) = Image.riscv64Instructions := by
  decide +kernel

theorem sites_fit :
    (sites.map (fun site => decide (site.offset % 2 = 0 ∧
      site.offset + site.encoding.bytes.length ≤ 1056))).all id = true := by
  decide +kernel

theorem decoded_at (m : RegisterMachine) (profile : DecodeProfile m)
    {site : Site} (member : site ∈ sites) :
    site.encoding.decode.run m = .ok site.instruction m := by
  have alternative : site ∈ sites0 ∨ site ∈ sites1 ∨ site ∈ sites2 ∨
      site ∈ sites3 ∨ site ∈ sites4 ∨ site ∈ sites5 ∨
      site ∈ sites6 ∨ site ∈ sites7 ∨ site ∈ sites8 ∨
      site ∈ sites9 ∨ site ∈ sites10 := by
    simpa only [sites, List.mem_append, or_assoc] using member
  rcases alternative with member | member | member | member | member | member | member | member | member | member | member
  · exact decode_sites0 m profile member
  · exact decode_sites1 m profile member
  · exact decode_sites2 m profile member
  · exact decode_sites3 m profile member
  · exact decode_sites4 m profile member
  · exact decode_sites5 m profile member
  · exact decode_sites6 m profile member
  · exact decode_sites7 m profile member
  · exact decode_sites8 m profile member
  · exact decode_sites9 m profile member
  · exact decode_sites10 m profile member

end Snappy.CompressBlock.RISCV64
