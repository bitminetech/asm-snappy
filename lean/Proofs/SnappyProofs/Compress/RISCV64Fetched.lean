import SnappyProofs.Compress.RISCV64Image
import SnappyProofs.Crc32c.RISCV64Linked

noncomputable section

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile Encoding LoadedSite Site)

private theorem markedWidth {site : Site} (member : site ∈ sites) :
    match site.2.1 with
    | .compressed word => isRVC word = true
    | .base word => isRVC (Sail.BitVec.extractLsb word 15 0) = false := by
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
    rfl | rfl | rfl <;> rfl

private theorem firstParcel (memory : Memory) (pc : Addr) :
    Sail.BitVec.extractLsb (memory.read32 pc) 15 0 = memory.read16 pc := by
  have word : BitVec.append (memory.read16 (pc + 2#64)) (memory.read16 pc) = memory.read32 pc := by
    simp only [Arm64.Memory.read32, Arm64.Memory.read16, BitVec.add_zero, BitVec.add_assoc]
    exact BitVec.append_assoc'
  rw [← word]
  exact BitVec.extractLsb'_append_eq_right

private theorem fetchedBits (memory : Memory) (pc : Addr) {site : Site}
    (member : site ∈ sites) (loaded : LoadedSite memory pc site) :
    instructionBits memory pc = site.2.1.fetchWord := by
  have width := markedWidth member
  unfold LoadedSite at loaded
  change (match site.2.1 with
    | .compressed word => memory.read16 pc = word
    | .base word => memory.read32 pc = word) at loaded
  unfold instructionBits
  cases shape : site.2.1 with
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
    have left := firstParcel memory pc
    rw [loaded] at left
    rw [← left, width, loaded]
    rfl

theorem retireLoaded (m final : RegisterMachine) (memory : Memory) (pc : Addr) {site : Site}
    (member : site ∈ sites) (loaded : LoadedSite memory pc site)
    (regPC : m.regs.get? .PC = some pc) (aligned : Sail.BitVec.access pc 0 = 0#1)
    (profile : DecodeProfile m) (bare : BareMachine m) (ram : RAMAgrees memory m)
    (allowed : FetchGrants memory m pc)
    (retire : (retireScalar site.2.1.bytes.length site.2.2).run m = .ok true final) :
    retireFetched.run m = .ok (some site.2.2) final := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have fetched := fetch_RAM m memory pc regPC aligned compressed bare ram allowed
  rw [fetchedBits memory pc member loaded] at fetched
  have decoded := decodedAt m profile member
  cases shape : site.2.1 with
  | compressed word =>
    rw [shape] at fetched decoded retire
    exact retireFetched_compressed m final word site.2.2 fetched compressed decoded retire
  | base word =>
    rw [shape] at fetched decoded retire
    exact retireFetched_base m final word site.2.2 fetched decoded retire

end Snappy.Compress.RISCV64
