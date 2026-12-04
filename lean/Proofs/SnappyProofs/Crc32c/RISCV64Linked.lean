import SnappyProofs.Crc32c.RISCV64Decode
import SnappyProofs.RISCV64Fetch

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

def Encoding.fetchWord : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

/-- A recorded instruction word is present at the live program counter. -/
def LoadedSite (memory : Memory) (pc : Addr) (site : Site) : Prop :=
  match site.encoding with
  | .compressed word => memory.read16 pc = word
  | .base word => memory.read32 pc = word

private theorem siteWidth {site : Site} (member : site ∈ sites) :
    match site.encoding with
    | .compressed word => isRVC word = true
    | .base word => isRVC (Sail.BitVec.extractLsb word 15 0) = false := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem firstHalfword (memory : Memory) (pc : Addr) :
    Sail.BitVec.extractLsb (memory.read32 pc) 15 0 = memory.read16 pc := by
  have whole : BitVec.append (memory.read16 (pc + 2#64)) (memory.read16 pc) = memory.read32 pc := by
    simp only [Arm64.Memory.read32, Arm64.Memory.read16, BitVec.add_zero, BitVec.add_assoc]
    exact BitVec.append_assoc'
  rw [← whole]
  exact BitVec.extractLsb'_append_eq_right

private theorem instructionBits_loaded (memory : Memory) (pc : Addr) {site : Site}
    (width : match site.encoding with
      | .compressed word => isRVC word = true
      | .base word => isRVC (Sail.BitVec.extractLsb word 15 0) = false)
    (loaded : LoadedSite memory pc site) :
    instructionBits memory pc = site.encoding.fetchWord := by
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

/-- Relate a checked instruction to real fetched retirement when the call owns
the model's required fetch granules. -/
theorem retire_loaded_encoding (m m' : RegisterMachine) (memory : Memory) (pc : Addr) {site : Site}
    (width : match site.encoding with
      | .compressed word => isRVC word = true
      | .base word => isRVC (Sail.BitVec.extractLsb word 15 0) = false)
    (loaded : LoadedSite memory pc site)
    (regPC : m.regs.get? .PC = some pc) (halfAligned : Sail.BitVec.access pc 0 = 0#1)
    (profile : DecodeProfile m) (bare : BareMachine m) (ram : RAMAgrees memory m)
    (allowed : FetchGrants memory m pc) (decoded : site.encoding.decode.run m = .ok site.instruction m)
    (retires : (retireScalar site.encoding.bytes.length site.instruction).run m = .ok true m') :
    retireFetched.run m = .ok (some site.instruction) m' := by
  have compressed := zca_at_misa m _ profile.misaValue (by decide +kernel)
  have fetched := fetch_RAM m memory pc regPC halfAligned compressed bare ram allowed
  rw [instructionBits_loaded memory pc width loaded] at fetched
  cases shape : site.encoding with
  | compressed word =>
    rw [shape] at fetched decoded retires
    exact retireFetched_compressed m m' word site.instruction fetched compressed decoded retires
  | base word =>
    rw [shape] at fetched decoded retires
    exact retireFetched_base m m' word site.instruction fetched decoded retires

theorem retire_loaded_site (m m' : RegisterMachine) (memory : Memory) (pc : Addr) {site : Site}
    (member : site ∈ sites) (loaded : LoadedSite memory pc site)
    (regPC : m.regs.get? .PC = some pc) (halfAligned : Sail.BitVec.access pc 0 = 0#1)
    (profile : DecodeProfile m) (bare : BareMachine m) (ram : RAMAgrees memory m)
    (allowed : FetchGrants memory m pc)
    (retires : (retireScalar site.encoding.bytes.length site.instruction).run m = .ok true m') :
    retireFetched.run m = .ok (some site.instruction) m' :=
  retire_loaded_encoding m m' memory pc (siteWidth member) loaded regPC halfAligned profile bare ram allowed
    (decoded_at m profile member) retires

/-- A four-byte aligned instruction fetch reads a full word. At a halfword
boundary, a base-width instruction needs two halfword fetches. -/
def fetchGranules (pc : Addr) (encoding : Encoding) : List (Addr × Nat) :=
  if is_aligned_vaddr (.Virtaddr pc) 4 then [(pc, 4)]
  else match encoding with
    | .compressed _ => [(pc, 2)]
    | .base _ => [(pc, 2), (pc + 2#64, 2)]

end Snappy.Crc32c.RISCV64
