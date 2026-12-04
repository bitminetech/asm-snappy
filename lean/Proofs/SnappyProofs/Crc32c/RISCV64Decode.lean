import SnappyProofs.RISCV64Scalar
import SnappyModels.Crc32c

noncomputable section

namespace Snappy.Crc32c.RISCV64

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

def tableOffset : Nat := 0xa84

/-- The instruction starts in the linked CRC-32C leaf. -/
def sites : List Site :=
  [⟨0, .compressed 0x6110, .C_LD (0, c 2, c 4)⟩,
   ⟨2, .compressed 0x6514, .C_LD (1, c 2, c 5)⟩,
   ⟨4, .compressed 0x96b2, .C_ADD (r 13, r 12)⟩,
   ⟨6, .base 0x00001717, .UTYPE (1, r 14, .AUIPC)⟩,
   ⟨10, .base 0xa7e70713, .ITYPE (0xa7e, r 14, r 14, .ADDI)⟩,
   ⟨14, .compressed 0x587d, .C_LI (63, r 16)⟩,
   ⟨16, .base 0x02085813, .SHIFTIOP (32, r 16, r 16, .SRLI)⟩,
   ⟨20, .compressed 0x87c2, .C_MV (r 15, r 16)⟩,
   ⟨22, .base 0x02d67163, .BTYPE (34, r 13, r 12, .BGEU)⟩,
   ⟨26, .base 0x00064283, .LOAD (0, r 12, r 5, true, 1)⟩,
   ⟨30, .compressed 0x0605, .C_ADDI (1, r 12)⟩,
   ⟨32, .base 0x00f2c2b3, .RTYPE (r 15, r 5, r 5, .XOR)⟩,
   ⟨36, .base 0x0ff2f293, .ITYPE (255, r 5, r 5, .ANDI)⟩,
   ⟨40, .compressed 0x028a, .C_SLLI (2, r 5)⟩,
   ⟨42, .compressed 0x92ba, .C_ADD (r 5, r 14)⟩,
   ⟨44, .base 0x0002e283, .LOAD (0, r 5, r 5, true, 4)⟩,
   ⟨48, .compressed 0x83a1, .C_SRLI (8, c 7)⟩,
   ⟨50, .base 0x0057c7b3, .RTYPE (r 5, r 15, r 15, .XOR)⟩,
   ⟨54, .compressed 0xb7c5, .C_J (-16)⟩,
   ⟨56, .base 0x0107c7b3, .RTYPE (r 16, r 15, r 15, .XOR)⟩,
   ⟨60, .base 0x00f7d293, .SHIFTIOP (15, r 15, r 5, .SRLI)⟩,
   ⟨64, .base 0x01179313, .SHIFTIOP (17, r 15, r 6, .SLLI)⟩,
   ⟨68, .base 0x0062e2b3, .RTYPE (r 6, r 5, r 5, .OR)⟩,
   ⟨72, .base 0x14506337, .UTYPE (0x14506, r 6, .LUI)⟩,
   ⟨76, .base 0xd5b30313, .ITYPE (0xd5b, r 6, r 6, .ADDI)⟩,
   ⟨80, .compressed 0x030e, .C_SLLI (3, r 6)⟩,
   ⟨82, .compressed 0x929a, .C_ADD (r 5, r 6)⟩,
   ⟨84, .compressed 0x1282, .C_SLLI (32, r 5)⟩,
   ⟨86, .base 0x0202d293, .SHIFTIOP (32, r 5, r 5, .SRLI)⟩,
   ⟨90, .base 0x0055b023, .STORE (0, r 5, r 11, 8)⟩,
   ⟨94, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨96, .compressed 0x8082, .C_JR (r 1)⟩]

def slot (index : Fin sites.length) : Site := sites[index.val]

theorem slot_mem (index : Fin sites.length) : slot index ∈ sites :=
  List.getElem_mem index.isLt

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
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, zicfilp, run_pause, ↓reduceIte]
    try rfl

end Snappy.Crc32c.RISCV64
