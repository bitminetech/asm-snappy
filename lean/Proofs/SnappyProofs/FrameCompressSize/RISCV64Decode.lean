import SnappyProofs.CompressSize.RISCV64Decode
import SnappyProofs.CompressSize.RISCV64Linked
import SnappyModels.FrameCompressSize

noncomputable section

namespace Snappy.FrameCompressSize.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar
open Snappy.CompressSize.RISCV64 (Encoding Encoding.bytes Encoding.decode Encoding.fetchWord
  Site Site.offset Site.encoding Site.instruction DecodeProfile LoadedSite)

private def r : BitVec 5 → regidx := .Regidx
private def c : BitVec 3 → cregidx := .Cregidx

/-- Instruction starts and exact encodings of the RV64 frame sizing core. -/
def instructionSites : List Site :=
  [⟨0, .compressed 0x6910, .C_LD (2, c 2, c 4)⟩,
   ⟨2, .compressed 0x62c1, .C_LUI (16, r 5)⟩,
   ⟨4, .compressed 0x12fd, .C_ADDI (63, r 5)⟩,
   ⟨6, .compressed 0x92b2, .C_ADD (r 5, r 12)⟩,
   ⟨8, .base 0x00c2ee63, .BTYPE (28, r 12, r 5, .BLTU)⟩,
   ⟨12, .base 0x0102d293, .SHIFTIOP (16, r 5, r 5, .SRLI)⟩,
   ⟨16, .compressed 0x028e, .C_SLLI (3, r 5)⟩,
   ⟨18, .base 0x02228293, .ITYPE (34, r 5, r 5, .ADDI)⟩,
   ⟨22, .compressed 0x92b2, .C_ADD (r 5, r 12)⟩,
   ⟨24, .base 0x00c2e663, .BTYPE (12, r 12, r 5, .BLTU)⟩,
   ⟨28, .base 0x0055b023, .STORE (0, r 5, r 11, 8)⟩,
   ⟨32, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨34, .compressed 0x8082, .C_JR (r 1)⟩,
   ⟨36, .compressed 0x450d, .C_LI (3, r 10)⟩,
   ⟨38, .compressed 0x8082, .C_JR (r 1)⟩]

theorem instruction_sites_image :
    instructionSites.map (fun site => site.encoding.bytes) = Image.riscv64Instructions := by
  decide +kernel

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
    {site : Site} (member : site ∈ instructionSites) :
    site.encoding.decode.run m = .ok site.instruction m := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have zicfilp := zicfilp_disabled_in_machine m profile.privilege profile.security
  simp only [instructionSites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, zicfilp, run_pause, ↓reduceIte]
    try rfl

private theorem siteWidth {site : Site} (member : site ∈ instructionSites) :
    match site.encoding with
    | .compressed word => isRVC word = true
    | .base word => isRVC (Sail.BitVec.extractLsb word 15 0) = false := by
  simp only [instructionSites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem firstHalfword (memory : Memory) (pc : Addr) :
    Sail.BitVec.extractLsb (memory.read32 pc) 15 0 = memory.read16 pc := by
  have whole : BitVec.append (memory.read16 (pc + 2#64)) (memory.read16 pc) = memory.read32 pc := by
    simp only [Arm64.Memory.read32, Arm64.Memory.read16, BitVec.add_zero, BitVec.add_assoc]
    exact BitVec.append_assoc'
  rw [← whole]
  exact BitVec.extractLsb'_append_eq_right

private theorem instructionBits_loaded (memory : Memory) (pc : Addr)
    {site : Site} (member : site ∈ instructionSites) (loaded : LoadedSite memory pc site) :
    instructionBits memory pc = site.encoding.fetchWord := by
  have width := siteWidth member
  unfold LoadedSite at loaded
  unfold instructionBits
  cases shape : site.encoding with
  | compressed word =>
    rw [shape] at loaded width
    change memory.read16 pc = word at loaded
    change isRVC word = true at width
    rw [loaded, width]
    rfl
  | base word =>
    rw [shape] at loaded width
    change memory.read32 pc = word at loaded
    change isRVC (Sail.BitVec.extractLsb word 15 0) = false at width
    have half := firstHalfword memory pc
    rw [loaded] at half
    rw [← half, width, loaded]
    rfl

/-- Every decoded frame-sizing instruction retires after a live fetch over
its actual granted RAM granules. -/
theorem retire_loaded_site (m m' : RegisterMachine) (memory : Memory) (pc : Addr) {site : Site}
    (member : site ∈ instructionSites) (loaded : LoadedSite memory pc site)
    (regPC : m.regs.get? .PC = some pc) (halfAligned : Sail.BitVec.access pc 0 = 0#1)
    (profile : DecodeProfile m) (bare : BareMachine m) (ram : RAMAgrees memory m)
    (allowed : FetchGrants memory m pc)
    (retires : (retireScalar site.encoding.bytes.length site.instruction).run m = .ok true m') :
    retireFetched.run m = .ok (some site.instruction) m' := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have fetched := fetch_RAM m memory pc regPC halfAligned compressed bare ram allowed
  rw [instructionBits_loaded memory pc member loaded] at fetched
  have decoded := decoded_at m profile member
  cases shape : site.encoding with
  | compressed word =>
    rw [shape] at fetched decoded retires
    exact retireFetched_compressed m m' word site.instruction fetched compressed decoded retires
  | base word =>
    rw [shape] at fetched decoded retires
    exact retireFetched_base m m' word site.instruction fetched decoded retires

end Snappy.FrameCompressSize.RISCV64
