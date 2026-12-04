import SnappyProofs.Uncompress.RISCV64Fetched
import SnappyProofs.GetUncompressedLength.RISCV64Path
import SnappyProofs.UncompressBlock.RISCV64Path
import SnappyProofs.ReadLength.RISCV64ImageFrame
import SnappyProofs.ReadLength.RISCV64Schedule

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site DecodeProfile LoadedSite)
open Snappy.ReadLength.RISCV64 (Event Region containsOffset instructionFetch separatedPoint)

def siteAt (offset : Nat) : Option Site := sites.find? fun site => site.1 == offset

def observed (cpu : CPU) (site : Site) : Event :=
  instructionFetch cpu.pc site.2.1.bytes.length ++ Snappy.GetUncompressedLength.RISCV64.wrapperData cpu site.2.2

def WrapperStep (base : Addr) (event : Event) (m final : RegisterMachine) : Prop :=
  ∃ (cpu : CPU) (site : Site), siteAt site.1 = some site ∧ RegistersAgree m cpu ∧
    cpu.pc = base + BitVec.ofNat 64 site.1 ∧ retireFetched.run m = .ok (some site.2.2) final ∧
    event = observed cpu site

theorem checked_wrapper {base : Addr} {event : Event} {m final : RegisterMachine}
    {cpu : CPU} {site : Site} {memory : Memory}
    (location : siteAt site.1 = some site) (regs : RegistersAgree m cpu)
    (pc : cpu.pc = base + BitVec.ofNat 64 site.1) (loaded : LoadedSite memory cpu.pc site)
    (aligned : Sail.BitVec.access cpu.pc 0 = 0#1) (profile : DecodeProfile m)
    (bare : BareMachine m) (ram : RAMAgrees memory m) (allowed : FetchGrants memory m cpu.pc)
    (step : (retireScalar site.2.1.bytes.length site.2.2).run m = .ok true final)
    (observation : event = observed cpu site) :
    WrapperStep base event m final :=
  ⟨cpu, site, location, regs, pc,
    retireLoaded m final memory cpu.pc (List.mem_of_find?_eq_some location) loaded regs.pc aligned
      profile bare ram allowed step, observation⟩

def wrapperCode (base : Addr) : Region := ⟨base, 140⟩
def readerCode (base : Addr) : Region := ⟨readerBase base, 76⟩
def decoderCode (base : Addr) : Region := Snappy.UncompressBlock.RISCV64.codeRegion (decoderBase base)

structure Geometry (base : Addr) : Prop where
  wrapper : (wrapperCode base).valid
  reader : (readerCode base).valid
  decoder : (decoderCode base).valid
  wrapReader : (wrapperCode base).disjoint (readerCode base)
  wrapDecoder : (wrapperCode base).disjoint (decoderCode base)
  readerDecoder : (readerCode base).disjoint (decoderCode base)

inductive Step (base : Addr) (event : Event) (m final : RegisterMachine) : Prop where
  | wrapper : WrapperStep base event m final → Step base event m final
  | reader : Snappy.ReadLength.RISCV64.Retirement (readerBase base) event m final → Step base event m final
  | decoder : Snappy.UncompressBlock.RISCV64.Retirement (decoderBase base) event m final → Step base event m final

def Path (base : Addr) : List Event → RegisterMachine → RegisterMachine → Prop
  | [], m, final => m = final
  | event :: rest, m, final => ∃ next, Step base event m next ∧ Path base rest next final

theorem Path.empty (base : Addr) (m : RegisterMachine) : Path base [] m m := rfl

theorem Path.cons {base : Addr} {event : Event} {rest : List Event} {m n final : RegisterMachine}
    (first : Step base event m n) (tail : Path base rest n final) : Path base (event :: rest) m final :=
  ⟨n, first, tail⟩

theorem Path.append {base : Addr} {head tail : List Event} {m n final : RegisterMachine}
    (first : Path base head m n) (last : Path base tail n final) : Path base (head ++ tail) m final := by
  induction head generalizing m with
  | nil => exact (show m = n from first).symm ▸ last
  | cons e rest ih =>
    obtain ⟨next, now, path⟩ := first
    exact .cons now (ih path)

theorem reader_path {base : Addr} {trace : List Event} {m final : RegisterMachine}
    (reader : Snappy.ReadLength.RISCV64.FetchedPath (readerBase base) trace m final) :
    Path base trace m final := by
  induction trace generalizing m with
  | nil => exact reader
  | cons row rest ih =>
    obtain ⟨next, head, tail⟩ := reader
    exact .cons (.reader head) (ih tail)

theorem decoder_path {base : Addr} {trace : List Event} {m final : RegisterMachine}
    (decoder : Snappy.UncompressBlock.RISCV64.Path (decoderBase base) trace m final) :
    Path base trace m final := by
  induction decoder with
  | done => exact .empty _ _
  | next first _ ih => exact .cons (.decoder first) ih

private theorem site_location {site : Site} (known : siteAt site.1 = some site) : site.1 < 140 := by
  have bound := siteFits site (List.mem_of_find?_eq_some known)
  have width : 0 < site.2.1.bytes.length := by
    cases site.2.1
    · change 0 < 2; decide
    · change 0 < 4; decide
  omega

private theorem wrapper_pc {base : Addr} {event : Event} {m final : RegisterMachine}
    (geometry : Geometry base) (retired : WrapperStep base event m final) :
    ∃ pc, m.regs.get? .PC = some pc ∧ (wrapperCode base).contains pc 1 := by
  obtain ⟨cpu, site, known, regs, here, _, _⟩ := retired
  refine ⟨cpu.pc, regs.pc, ?_⟩
  rw [here]
  exact containsOffset geometry.wrapper (by change site.1 + 1 ≤ 140; have bound := site_location known; omega) (by decide)

private theorem reader_pc {base : Addr} {event : Event} {m final : RegisterMachine}
    (geometry : Geometry base) (retired : Snappy.ReadLength.RISCV64.Retirement (readerBase base) event m final) :
    ∃ pc, m.regs.get? .PC = some pc ∧ (readerCode base).contains pc 1 := by
  obtain ⟨cpu, site, member, regs, here, _, _⟩ := retired
  refine ⟨cpu.pc, regs.pc, ?_⟩
  rw [here]
  have bound := Snappy.ReadLength.RISCV64.siteFits _ (Snappy.ReadLength.RISCV64.reviewedEncoding member)
  exact containsOffset geometry.reader (by change site.1 + 1 ≤ 76; omega) (by decide)

private theorem decoder_pc {base : Addr} {event : Event} {m final : RegisterMachine}
    (geometry : Geometry base) (retired : Snappy.UncompressBlock.RISCV64.Retirement (decoderBase base) event m final) :
    ∃ pc, m.regs.get? .PC = some pc ∧ (decoderCode base).contains pc 1 := by
  obtain ⟨cpu, site, member, regs, here, _, _⟩ := retired
  refine ⟨cpu.pc, regs.pc, ?_⟩
  rw [here]
  have inside := Snappy.UncompressBlock.RISCV64.site_offset_lt member
  exact containsOffset geometry.decoder (by change site.1 + 1 ≤ 304; omega) (by decide)

private theorem no_two {a b : Region} {m : RegisterMachine} (apart : a.disjoint b)
    (left : ∃ pc, m.regs.get? .PC = some pc ∧ a.contains pc 1)
    (right : ∃ pc, m.regs.get? .PC = some pc ∧ b.contains pc 1) : False := by
  obtain ⟨pc, value, atA⟩ := left
  obtain ⟨other, eq, atB⟩ := right
  have same := Option.some.inj (value.symm.trans eq)
  exact separatedPoint apart atA (same.symm ▸ atB)

private theorem wrappers_unique {base : Addr} {a b : Event} {m left right : RegisterMachine}
    (one : WrapperStep base a m left) (two : WrapperStep base b m right) : left = right ∧ a = b := by
  obtain ⟨s, site, known, regs, pc, result, rfl⟩ := one
  obtain ⟨v, other, knownOther, regsOther, pcOther, resultOther, rfl⟩ := two
  have packets := EStateM.Result.ok.inj (result.symm.trans resultOther)
  have samePC := Option.some.inj (regs.pc.symm.trans regsOther.pc)
  have addresses := (BitVec.add_right_inj base).mp (pc.symm.trans (samePC.trans pcOther))
  have common : site.1 = other.1 := by
    have bits := congrArg BitVec.toNat addresses
    have l := site_location known
    have r := site_location knownOther
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : site.1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : other.1 < 2 ^ 64)] using bits
  have sitesEqual := Option.some.inj (known.symm.trans (common.symm ▸ knownOther))
  subst other
  have data := Snappy.GetUncompressedLength.RISCV64.wrapperData_agree s v
    (fun register => Option.some.inj ((regs.gprs register).symm.trans (regsOther.gprs register))) site.2.2
  exact ⟨packets.2, by simp only [observed, samePC, data]⟩

theorem Step.deterministic {base : Addr} {m left right : RegisterMachine} {a b : Event}
    (layout : Geometry base) (one : Step base a m left) (two : Step base b m right) :
    left = right ∧ a = b := by
  cases one with
  | wrapper x =>
    cases two with
    | wrapper y => exact wrappers_unique x y
    | reader y => exact False.elim (no_two layout.wrapReader (wrapper_pc layout x) (reader_pc layout y))
    | decoder y => exact False.elim (no_two layout.wrapDecoder (wrapper_pc layout x) (decoder_pc layout y))
  | reader x =>
    cases two with
    | wrapper y => exact False.elim (no_two layout.wrapReader (wrapper_pc layout y) (reader_pc layout x))
    | reader y => exact x.deterministic y
    | decoder y => exact False.elim (no_two layout.readerDecoder (reader_pc layout x) (decoder_pc layout y))
  | decoder x =>
    cases two with
    | wrapper y => exact False.elim (no_two layout.wrapDecoder (wrapper_pc layout y) (decoder_pc layout x))
    | reader y => exact False.elim (no_two layout.readerDecoder (reader_pc layout y) (decoder_pc layout x))
    | decoder y => exact x.deterministic y

def Terminal (base : Addr) (pc : Addr) : Prop :=
  ¬ (wrapperCode base).contains pc 1 ∧ ¬ (readerCode base).contains pc 1 ∧ ¬ (decoderCode base).contains pc 1

private theorem no_step {base terminal : Addr} {start final : RegisterMachine} {event : Event}
    (layout : Geometry base) (outside : Terminal base terminal)
    (pc : start.regs.get? .PC = some terminal) (live : Step base event start final) : False := by
  cases live with
  | wrapper retired =>
    obtain ⟨actual, atPC, located⟩ := wrapper_pc layout retired
    exact outside.1 (Option.some.inj (atPC.symm.trans pc) ▸ located)
  | reader retired =>
    obtain ⟨actual, atPC, located⟩ := reader_pc layout retired
    exact outside.2.1 (Option.some.inj (atPC.symm.trans pc) ▸ located)
  | decoder retired =>
    obtain ⟨actual, atPC, located⟩ := decoder_pc layout retired
    exact outside.2.2 (Option.some.inj (atPC.symm.trans pc) ▸ located)

theorem Path.unique {base terminal : Addr} {s l r : RegisterMachine} {a b : List Event}
    (layout : Geometry base) (outside : Terminal base terminal)
    (left : Path base a s l) (right : Path base b s r)
    (endLeft : l.regs.get? .PC = some terminal) (endRight : r.regs.get? .PC = some terminal) :
    l = r ∧ a = b := by
  induction a generalizing s b with
  | nil =>
    have eq : s = l := left
    subst s
    cases b with
    | nil => exact ⟨right, rfl⟩
    | cons event tail =>
      obtain ⟨_, head, _⟩ := right
      exact False.elim (no_step layout outside endLeft head)
  | cons event tail ih =>
    obtain ⟨next, head, remaining⟩ := left
    cases b with
    | nil =>
      have eq : s = r := right
      subst s
      exact False.elim (no_step layout outside endRight head)
    | cons other rest =>
      obtain ⟨nextOther, headOther, remainingOther⟩ := right
      obtain ⟨same, tag⟩ := head.deterministic layout headOther
      subst nextOther
      obtain ⟨finish, events⟩ := ih remaining remainingOther
      exact ⟨finish, by rw [tag, events]⟩

end Snappy.Uncompress.RISCV64
