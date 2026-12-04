import SnappyProofs.Crc32c.RISCV64Decode
import SnappyModels.Uncompress

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile Encoding Site)

private def r : BitVec 5 → regidx := .Regidx
private def c : BitVec 3 → cregidx := .Cregidx

def readerBase (base : Addr) : Addr := base - 1920
def decoderBase (base : Addr) : Addr := base - 1840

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
   ⟨40, .base 0x859ff0ef, .JAL (-1960, r 1)⟩,
   ⟨44, .compressed 0xe529, .C_BNEZ (37, c 2)⟩,
   ⟨46, .compressed 0x7386, .C_LDSP (12, r 7)⟩,
   ⟨48, .compressed 0x7e26, .C_LDSP (13, r 28)⟩,
   ⟨50, .base 0x0004b283, .LOAD (0, r 9, r 5, false, 8)⟩,
   ⟨54, .compressed 0x4361, .C_LI (24, r 6)⟩,
   ⟨56, .base 0x0262ee63, .BTYPE (60, r 6, r 5, .BLTU)⟩,
   ⟨60, .base 0x406282b3, .RTYPE (r 6, r 5, r 5, .SUB)⟩,
   ⟨64, .base 0x0272ea63, .BTYPE (52, r 7, r 5, .BLTU)⟩,
   ⟨68, .compressed 0x62c6, .C_LDSP (10, r 5)⟩,
   ⟨70, .compressed 0x92f2, .C_ADD (r 5, r 28)⟩,
   ⟨72, .compressed 0xe896, .C_SDSP (10, r 5)⟩,
   ⟨74, .compressed 0x62e6, .C_LDSP (11, r 5)⟩,
   ⟨76, .base 0x41c282b3, .RTYPE (r 28, r 5, r 5, .SUB)⟩,
   ⟨80, .compressed 0xec96, .C_SDSP (11, r 5)⟩,
   ⟨82, .base 0x01848293, .ITYPE (24, r 9, r 5, .ADDI)⟩,
   ⟨86, .compressed 0xf096, .C_SDSP (12, r 5)⟩,
   ⟨88, .compressed 0xf49e, .C_SDSP (13, r 7)⟩,
   ⟨90, .compressed 0x0888, .C_ADDI4SPN (c 2, 20)⟩,
   ⟨92, .compressed 0x108c, .C_ADDI4SPN (c 3, 24)⟩,
   ⟨94, .base 0x873ff0ef, .JAL (-1934, r 1)⟩,
   ⟨98, .compressed 0xe911, .C_BNEZ (10, c 2)⟩,
   ⟨100, .compressed 0x72a6, .C_LDSP (13, r 5)⟩,
   ⟨102, .compressed 0x4361, .C_LI (24, r 6)⟩,
   ⟨104, .base 0x0064b423, .STORE (8, r 6, r 9, 8)⟩,
   ⟨108, .base 0x0054b823, .STORE (16, r 5, r 9, 8)⟩,
   ⟨112, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨114, .compressed 0xa011, .C_J (2)⟩,
   ⟨116, .compressed 0x4505, .C_LI (1, r 10)⟩,
   ⟨118, .compressed 0x6082, .C_LDSP (0, r 1)⟩,
   ⟨120, .compressed 0x64a2, .C_LDSP (1, r 9)⟩,
   ⟨122, .compressed 0x6942, .C_LDSP (2, r 18)⟩,
   ⟨124, .compressed 0x69e2, .C_LDSP (3, r 19)⟩,
   ⟨126, .compressed 0x7a02, .C_LDSP (4, r 20)⟩,
   ⟨128, .compressed 0x7aa2, .C_LDSP (5, r 21)⟩,
   ⟨130, .compressed 0x7b42, .C_LDSP (6, r 22)⟩,
   ⟨132, .compressed 0x7be2, .C_LDSP (7, r 23)⟩,
   ⟨134, .compressed 0x6c06, .C_LDSP (8, r 24)⟩,
   ⟨136, .compressed 0x6165, .C_ADDI16SP (7)⟩,
   ⟨138, .compressed 0x8082, .C_JR (r 1)⟩]

theorem sites_image : sites.map (fun site => site.2.1.bytes) = Image.riscv64Instructions := by
  decide +kernel

theorem siteFits : ∀ site ∈ sites, site.1 + site.2.1.bytes.length ≤ 140 := by decide +kernel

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
    rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
      compressed, zicfilp, pauseEnabled, ↓reduceIte]
    try rfl

end Snappy.Uncompress.RISCV64
