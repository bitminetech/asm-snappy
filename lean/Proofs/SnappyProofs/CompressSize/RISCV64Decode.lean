import SnappyProofs.RISCV64Scalar
import SnappyModels.CompressSize

noncomputable section

namespace Snappy.CompressSize.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

/-- An instruction's original encoding carries its architectural width. -/
inductive Encoding where
  | compressed (word : BitVec 16)
  | base (word : BitVec 32)

private def littleEndian {width : Nat} (bytes : Nat) (word : BitVec width) : List UInt8 :=
  (List.range bytes).map fun i => UInt8.ofNat (word.toNat >>> (8 * i))

def Encoding.bytes : Encoding → List UInt8
  | .compressed word => littleEndian 2 word
  | .base word => littleEndian 4 word

noncomputable def Encoding.decode : Encoding → SailM instruction
  | .compressed word => encdec_compressed_backwards word
  | .base word => encdec_backwards word

abbrev Site := Nat × Encoding × instruction

abbrev Site.offset (site : Site) : Nat := site.1
abbrev Site.encoding (site : Site) : Encoding := site.2.1
abbrev Site.instruction (site : Site) : instruction := site.2.2

private def r : BitVec 5 → regidx := .Regidx
private def c : BitVec 3 → cregidx := .Cregidx

/-- Ordered instruction starts of the linked block sizing core. -/
def sites : List Site :=
  [⟨0, .compressed 0x6910, .C_LD (2, c 2, c 4)⟩,
   ⟨2, .compressed 0x52fd, .C_LI (63, r 5)⟩,
   ⟨4, .base 0x0202d293, .SHIFTIOP (32, r 5, r 5, .SRLI)⟩,
   ⟨8, .base 0x02c2e963, .BTYPE (50, r 12, r 5, .BLTU)⟩,
   ⟨12, .base 0x00261313, .SHIFTIOP (2, r 12, r 6, .SLLI)⟩,
   ⟨16, .compressed 0x9332, .C_ADD (r 6, r 12)⟩,
   ⟨18, .base 0x00431293, .SHIFTIOP (4, r 6, r 5, .SLLI)⟩,
   ⟨22, .compressed 0x9316, .C_ADD (r 6, r 5)⟩,
   ⟨24, .base 0x00831293, .SHIFTIOP (8, r 6, r 5, .SLLI)⟩,
   ⟨28, .compressed 0x9316, .C_ADD (r 6, r 5)⟩,
   ⟨30, .base 0x01031293, .SHIFTIOP (16, r 6, r 5, .SLLI)⟩,
   ⟨34, .compressed 0x9316, .C_ADD (r 6, r 5)⟩,
   ⟨36, .compressed 0x0306, .C_SLLI (1, r 6)⟩,
   ⟨38, .compressed 0x9332, .C_ADD (r 6, r 12)⟩,
   ⟨40, .base 0x02235313, .SHIFTIOP (34, r 6, r 6, .SRLI)⟩,
   ⟨44, .compressed 0x9332, .C_ADD (r 6, r 12)⟩,
   ⟨46, .base 0x03830313, .ITYPE (56, r 6, r 6, .ADDI)⟩,
   ⟨50, .base 0x0065b023, .STORE (0, r 6, r 11, 8)⟩,
   ⟨54, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨56, .compressed 0x8082, .C_JR (r 1)⟩,
   ⟨58, .compressed 0x450d, .C_LI (3, r 10)⟩,
   ⟨60, .compressed 0x8082, .C_JR (r 1)⟩]

theorem sites_image :
    sites.map (fun site => site.encoding.bytes) = Image.riscv64Instructions := by
  decide +kernel

structure DecodeProfile (m : RegisterMachine) : Prop where
  misaValue : m.regs.get? .misa = some 0x800000000014112d
  privilege : m.regs.get? .cur_privilege = some .Machine
  security : m.regs.get? .mseccfg = some 0

private theorem run_decode_register (word : BitVec 5) (m : RegisterMachine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem run_pause (m : RegisterMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decoded_at (m : RegisterMachine) (profile : DecodeProfile m)
    {site : Site} (member : site ∈ sites) :
    site.encoding.decode.run m = .ok site.instruction m := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have zicfilp := zicfilp_disabled_in_machine m profile.privilege profile.security
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, zicfilp, run_pause, ↓reduceIte]
    try rfl

end Snappy.CompressSize.RISCV64
