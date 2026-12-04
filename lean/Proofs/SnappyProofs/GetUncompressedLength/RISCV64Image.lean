import SnappyProofs.Crc32c.RISCV64Decode
import SnappyModels.GetUncompressedLength

noncomputable section

namespace Snappy.GetUncompressedLength.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile Encoding Site)

private def r : BitVec 5 → regidx := .Regidx
private def c : BitVec 3 → cregidx := .Cregidx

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
   ⟨20, .compressed 0x84ae, .C_MV (r 9, r 11)⟩,
   ⟨22, .base 0x00853283, .LOAD (8, r 10, r 5, false, 8)⟩,
   ⟨26, .compressed 0x92aa, .C_ADD (r 5, r 10)⟩,
   ⟨28, .compressed 0xe896, .C_SDSP (10, r 5)⟩,
   ⟨30, .base 0x01053283, .LOAD (16, r 10, r 5, false, 8)⟩,
   ⟨34, .compressed 0xec96, .C_SDSP (11, r 5)⟩,
   ⟨36, .compressed 0x0888, .C_ADDI4SPN (c 2, 20)⟩,
   ⟨38, .compressed 0x108c, .C_ADDI4SPN (c 3, 24)⟩,
   ⟨40, .base 0x8a9ff0ef, .JAL (-1880, r 1)⟩,
   ⟨44, .compressed 0xe501, .C_BNEZ (4, c 2)⟩,
   ⟨46, .compressed 0x7286, .C_LDSP (12, r 5)⟩,
   ⟨48, .base 0x0054b023, .STORE (0, r 5, r 9, 8)⟩,
   ⟨52, .compressed 0x6082, .C_LDSP (0, r 1)⟩,
   ⟨54, .compressed 0x64a2, .C_LDSP (1, r 9)⟩,
   ⟨56, .compressed 0x6942, .C_LDSP (2, r 18)⟩,
   ⟨58, .compressed 0x69e2, .C_LDSP (3, r 19)⟩,
   ⟨60, .compressed 0x7a02, .C_LDSP (4, r 20)⟩,
   ⟨62, .compressed 0x7aa2, .C_LDSP (5, r 21)⟩,
   ⟨64, .compressed 0x7b42, .C_LDSP (6, r 22)⟩,
   ⟨66, .compressed 0x7be2, .C_LDSP (7, r 23)⟩,
   ⟨68, .compressed 0x6c06, .C_LDSP (8, r 24)⟩,
   ⟨70, .compressed 0x6165, .C_ADDI16SP 7⟩,
   ⟨72, .compressed 0x8082, .C_JR (r 1)⟩]

theorem sites_image : sites.map (fun site => site.2.1.bytes) = Image.riscv64Instructions := by
  decide +kernel

theorem siteFits : ∀ site ∈ sites, site.1 + site.2.1.bytes.length ≤ 74 := by decide +kernel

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
    rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
      compressed, zicfilp, pauseEnabled, ↓reduceIte]
    try rfl

end Snappy.GetUncompressedLength.RISCV64
