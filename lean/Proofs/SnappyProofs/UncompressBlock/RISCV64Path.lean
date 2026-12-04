import SnappyProofs.UncompressBlock.RISCV64Fetched
import SnappyProofs.ReadLength.RISCV64Fetched
import SnappyProofs.ReadLength.RISCV64Footprint

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile LoadedSite Site)
open Snappy.ReadLength.RISCV64 (Event Region Access containsOffset instructionFetch)

/-- The 302-byte body is followed by two readable executable bytes, because
Sail fetches a full 32-bit parcel at a 4-byte-aligned compressed return. -/
def codeRegion (base : Addr) : Region := ⟨base, 304⟩

def siteAt (offset : Nat) : Option Site := sites.find? (fun site => site.1 == offset)

def dataOperations (register : Reg → Addr) : instruction → Event
  | .C_LD (displacement, base, _) =>
    let .Regidx index := creg2reg_idx base
    [⟨.read, register index + (displacement.append 0#3).setWidth 64, 8⟩]
  | .LOAD (displacement, .Regidx base, _, _, width) =>
    [⟨.read, register base + displacement.signExtend 64, width.toNat⟩]
  | .STORE (displacement, _, .Regidx base, width) =>
    [⟨.write, register base + displacement.signExtend 64, width.toNat⟩]
  | _ => []

private theorem dataOperations_no_fetch (register : Reg → Addr) (ins : instruction) (a : Access)
    (listed : a ∈ dataOperations register ins) : a.kind ≠ .fetch := by
  cases ins <;> try exact False.elim (List.not_mem_nil listed)
  case C_LD fields =>
    obtain ⟨displacement, base, dst⟩ := fields
    change a ∈ (let .Regidx index := creg2reg_idx base
      ([⟨.read, register index + (displacement.append 0#3).setWidth 64, 8⟩] : Event)) at listed
    cases converted : creg2reg_idx base
    rw [converted] at listed
    have present : a = _ := List.mem_singleton.mp listed
    rw [present]
    intro impossible
    cases impossible
  case LOAD fields =>
    obtain ⟨displacement, ⟨base⟩, dst, signed, width⟩ := fields
    have present : a = _ := List.mem_singleton.mp listed
    rw [present]
    intro impossible
    cases impossible
  case STORE fields =>
    obtain ⟨displacement, src, ⟨base⟩, width⟩ := fields
    have present : a = _ := List.mem_singleton.mp listed
    rw [present]
    intro impossible
    cases impossible

def observed (s : CPU) (site : Site) : Event :=
  instructionFetch s.pc site.2.1.bytes.length ++ dataOperations s.reg site.2.2

def Retirement (base : Addr) (event : Event) (m final : RegisterMachine) : Prop :=
  ∃ (view : CPU) (site : Site), siteAt site.1 = some site ∧ RegistersAgree m view ∧
    view.pc = base + BitVec.ofNat 64 site.1 ∧ retireFetched.run m = .ok (some site.2.2) final ∧
    event = observed view site

theorem Retirement.checked {base : Addr} {m final : RegisterMachine} {memory : Memory}
    {s : CPU} {site : Site}
    (lookup : siteAt site.1 = some site)
    (placement : s.pc = base + BitVec.ofNat 64 site.1)
    (loaded : LoadedSite memory s.pc site) (regs : RegistersAgree m s)
    (halfAligned : Sail.BitVec.access s.pc 0 = 0#1)
    (profile : DecodeProfile m) (bare : BareMachine m) (ram : RAMAgrees memory m)
    (allowed : FetchGrants memory m s.pc)
    (retire : (retireScalar site.2.1.bytes.length site.2.2).run m = .ok true final) :
    Retirement base (observed s site) m final :=
  ⟨s, site, lookup, regs, placement,
    retireLoaded m final memory s.pc (List.mem_of_find?_eq_some lookup) loaded regs.pc halfAligned
      profile bare ram allowed retire, rfl⟩

private theorem all_site_offsets : sites.all (fun site => decide (site.1 ≤ 300)) = true := by decide +kernel

theorem site_offset_le {site : Site} (known : siteAt site.1 = some site) : site.1 ≤ 300 :=
  of_decide_eq_true (List.all_eq_true.mp all_site_offsets site (List.mem_of_find?_eq_some known))

theorem site_offset_lt {site : Site} (known : siteAt site.1 = some site) : site.1 < 302 := by
  have := site_offset_le known
  omega

theorem Retirement.deterministic {base : Addr} {a b : Event} {m left right : RegisterMachine}
    (first : Retirement base a m left) (second : Retirement base b m right) :
    left = right ∧ a = b := by
  obtain ⟨s, site, checked, view, pc, retired, rfl⟩ := first
  obtain ⟨v, other, checkedOther, viewOther, pcOther, retiredOther, rfl⟩ := second
  have packet := EStateM.Result.ok.inj (retired.symm.trans retiredOther)
  have samePC := Option.some.inj (view.pc.symm.trans viewOther.pc)
  have sameAddress := (BitVec.add_right_inj base).mp (pc.symm.trans (samePC.trans pcOther))
  have small := site_offset_lt checked
  have smallOther := site_offset_lt checkedOther
  have sameOffset : site.1 = other.1 := by
    have bits := congrArg BitVec.toNat sameAddress
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : site.1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : other.1 < 2 ^ 64)] using bits
  have same := Option.some.inj (checked.symm.trans (sameOffset.symm ▸ checkedOther))
  subst other
  have registers : s.reg = v.reg := funext (fun r => Option.some.inj ((view.gprs r).symm.trans (viewOther.gprs r)))
  have data := congrArg (fun regs => dataOperations regs site.2.2) registers
  exact ⟨packet.2, by simp only [observed, samePC, data]⟩

inductive Path (base : Addr) : List Event → RegisterMachine → RegisterMachine → Prop where
  | done (m : RegisterMachine) : Path base [] m m
  | next {event events before middle final} :
      Retirement base event before middle → Path base events middle final →
      Path base (event :: events) before final

theorem Path.append {base : Addr} {a b : List Event} {m n final : RegisterMachine}
    (head : Path base a m n) (tail : Path base b n final) : Path base (a ++ b) m final := by
  induction head with
  | done => exact tail
  | next first _ ih => exact .next first (ih tail)

theorem Retirement.fetch_within {base : Addr} {event : Event} {start final : RegisterMachine}
    (valid : (codeRegion base).valid) (executed : Retirement base event start final) :
    ∀ operation ∈ event, operation.kind = .fetch → (codeRegion base).contains operation.address operation.size := by
  obtain ⟨view, site, known, _, pc, _, rfl⟩ := executed
  have small := site_offset_le known
  have wordFits : site.1 + 4 ≤ 304 := by omega
  have compactFits : site.1 + 2 ≤ 304 := by omega
  have highFits : site.1 + 2 + 2 ≤ 304 := by omega
  intro operation picked isFetch
  simp only [observed, List.mem_append] at picked
  rcases picked with fromCode | fromData
  · unfold instructionFetch at fromCode
    by_cases word : view.pc.toNat % 4 = 0
    · rw [ite_eq_left word] at fromCode
      obtain rfl := List.mem_singleton.mp fromCode
      rw [pc]
      exact containsOffset (r := codeRegion base) (width := 4) valid wordFits (by decide)
    · rw [ite_eq_right word] at fromCode
      split at fromCode
      · obtain rfl := List.mem_singleton.mp fromCode
        rw [pc]
        exact containsOffset (r := codeRegion base) (width := 2) valid compactFits (by decide)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at fromCode
        rcases fromCode with rfl | rfl
        · rw [pc]
          exact containsOffset (r := codeRegion base) (width := 2) valid compactFits (by decide)
        · rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact containsOffset (r := codeRegion base) (width := 2) valid highFits (by decide)
  · exact False.elim ((dataOperations_no_fetch _ _ _ fromData) isFetch)

end Snappy.UncompressBlock.RISCV64
