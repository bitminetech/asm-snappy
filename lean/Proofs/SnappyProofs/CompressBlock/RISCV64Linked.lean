import SnappyProofs.CompressBlock.RISCV64Decode
import SnappyProofs.Crc32c.RISCV64Linked

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile Encoding Site LoadedSite)

set_option maxRecDepth 65536

private def Encoding.hasWidth : Encoding → Bool
  | .compressed word => isRVC word
  | .base word => !isRVC (Sail.BitVec.extractLsb word 15 0)

/-- Decoding at each reviewed PC uses exactly the advertised instruction width. -/
theorem sites_width : (sites.map (fun site => Encoding.hasWidth site.encoding)).all id = true := by
  decide +kernel

private theorem firstHalfword (memory : Memory) (pc : Addr) :
    Sail.BitVec.extractLsb (memory.read32 pc) 15 0 = memory.read16 pc := by
  have joined : BitVec.append (memory.read16 (pc + 2#64)) (memory.read16 pc) = memory.read32 pc := by
    simp only [Arm64.Memory.read32, Arm64.Memory.read16, BitVec.add_zero, BitVec.add_assoc]
    exact BitVec.append_assoc'
  rw [← joined]
  exact BitVec.extractLsb'_append_eq_right

theorem instructionBits_loaded (memory : Memory) (pc : Addr)
    {site : Site} (member : site ∈ sites) (loaded : LoadedSite memory pc site) :
    instructionBits memory pc = site.encoding.fetchWord := by
  have width := List.all_eq_true.mp sites_width _ (List.mem_map_of_mem member)
  unfold LoadedSite at loaded
  unfold instructionBits
  cases shape : site.encoding with
  | compressed word =>
    rw [shape] at loaded
    change memory.read16 pc = word at loaded
    have compressed : isRVC word = true := by
      change Encoding.hasWidth site.encoding = true at width
      rw [shape] at width
      exact width
    rw [loaded, compressed]
    rfl
  | base word =>
    rw [shape] at loaded
    change memory.read32 pc = word at loaded
    have full : isRVC (Sail.BitVec.extractLsb word 15 0) = false := by
      change Encoding.hasWidth site.encoding = true at width
      rw [shape] at width
      cases short : isRVC (Sail.BitVec.extractLsb word 15 0) <;>
        simp [Encoding.hasWidth, short] at width ⊢
    have half := firstHalfword memory pc
    rw [loaded] at half
    rw [← half, full, loaded]
    rfl

/-- A retired instruction is selected by the exact live Sail fetch/decode
path, with its fetch granules granted under the loader-established RAM view. -/
theorem retire_loaded_site (m m' : RegisterMachine) (memory : Memory) (pc : Addr) {site : Site}
    (member : site ∈ sites) (loaded : LoadedSite memory pc site)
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

end Snappy.CompressBlock.RISCV64
