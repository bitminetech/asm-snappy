import SnappyProofs.Compress.RISCV64Encoder
import SnappyProofs.Compress.RISCV64Fetched
import SnappyProofs.ReadLength.RISCV64ImageFrame

noncomputable section

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Access Event Region containsOffset instructionFetch)
open Snappy.Crc32c.RISCV64 (Site DecodeProfile LoadedSite)

namespace Encoder

def Image.WellFormed (image : Image) : Prop :=
  image.extent ≤ 2 ^ 64 ∧ ∀ row ∈ image.sites, row.1 < image.pcExtent

theorem data_agree (s t : CPU) (same : ∀ r, s.reg r = t.reg r) (ins : instruction) :
    data s ins = data t ins := congrArg (fun regs => dataAt regs ins) (funext same)

theorem Retirement.pc {image : Image} {code : Addr} {event : Event} {m n : RegisterMachine}
    (wellFormed : image.WellFormed) (valid : (image.pcRegion code).valid)
    (step : Retirement image code event m n) :
    ∃ pc, m.regs.get? .PC = some pc ∧ (image.pcRegion code).contains pc 1 := by
  obtain ⟨cpu, row, loc, regs, address, _, _⟩ := step
  have bound := wellFormed.2 row (List.mem_of_find?_eq_some loc)
  refine ⟨cpu.pc, regs.pc, ?_⟩
  rw [address]
  exact containsOffset valid (by change row.1 + 1 ≤ image.pcExtent; omega) (by decide)

theorem Retirement.deterministic {image : Image} {code : Addr} {a b : Event}
    {m left right : RegisterMachine} (wellFormed : image.WellFormed)
    (one : Retirement image code a m left) (two : Retirement image code b m right) :
    left = right ∧ a = b := by
  obtain ⟨s, row, loc, regs, pc, ran, rfl⟩ := one
  obtain ⟨t, other, otherLoc, otherRegs, otherPC, otherRan, rfl⟩ := two
  have final := EStateM.Result.ok.inj (ran.symm.trans otherRan)
  have samePC := Option.some.inj (regs.pc.symm.trans otherRegs.pc)
  have addresses := (BitVec.add_right_inj code).mp (pc.symm.trans (samePC.trans otherPC))
  have offsets : row.1 = other.1 := by
    have bits := congrArg BitVec.toNat addresses
    have left := wellFormed.2 row (List.mem_of_find?_eq_some loc)
    have right := wellFormed.2 other (List.mem_of_find?_eq_some otherLoc)
    have extent := wellFormed.1
    have inside : image.pcExtent ≤ image.extent := Nat.sub_le _ _
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : row.1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : other.1 < 2 ^ 64)] using bits
  have rows := Option.some.inj (loc.symm.trans (offsets.symm ▸ otherLoc))
  subst other
  have accesses := data_agree s t
    (fun r => Option.some.inj ((regs.gprs r).symm.trans (otherRegs.gprs r))) row.2.2
  exact ⟨final.2, by rw [samePC, accesses]⟩

theorem Path.append {image : Image} {code : Addr} {head tail : List Event}
    {start middle final : RegisterMachine} (first : Path image code head start middle)
    (suffix : Path image code tail middle final) : Path image code (head ++ tail) start final := by
  induction first with
  | done => exact suffix
  | next step _ ih => exact .next step (ih suffix)

end Encoder

def wrapperImage : Encoder.Image := (sites, 220)

theorem wrapperImage_wellFormed : wrapperImage.WellFormed := by
  refine ⟨by decide, ?_⟩
  intro row member
  have bounded := siteFits row member
  have width : 0 < row.2.1.bytes.length := by
    cases row.2.1 <;> first | exact (by decide : 0 < 2) | exact (by decide : 0 < 4)
  change row.1 < 218
  omega

theorem wrapper_retire {base : Addr} {event : Event} {m n : RegisterMachine}
    {cpu : CPU} {site : Site} {memory : Memory}
    (location : sites.find? (fun row => row.1 == site.1) = some site)
    (regs : RegistersAgree m cpu) (pc : cpu.pc = base + BitVec.ofNat 64 site.1)
    (loaded : LoadedSite memory cpu.pc site)
    (aligned : Sail.BitVec.access cpu.pc 0 = 0#1) (profile : DecodeProfile m)
    (bare : BareMachine m) (ram : RAMAgrees memory m) (allowed : FetchGrants memory m cpu.pc)
    (step : (retireScalar site.2.1.bytes.length site.2.2).run m = .ok true n)
    (observation : event = instructionFetch cpu.pc site.2.1.bytes.length ++ Encoder.data cpu site.2.2) :
    Encoder.Retirement wrapperImage base event m n :=
  ⟨cpu, site, location, regs, pc,
    retireLoaded m n memory cpu.pc (List.mem_of_find?_eq_some location) loaded regs.pc aligned
      profile bare ram allowed step, observation⟩

end Snappy.Compress.RISCV64
