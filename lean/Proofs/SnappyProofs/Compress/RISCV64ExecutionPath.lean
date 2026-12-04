import SnappyProofs.Compress.RISCV64Invocation
import SnappyProofs.CompressSize.RISCV64Execution

noncomputable section

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region containsOffset separatedPoint instructionFetch)

namespace Size

open Snappy.CompressSize.RISCV64 (Site)

def atOffset (offset : Nat) : Option Site := Snappy.CompressSize.RISCV64.sites.find? (fun row => row.offset == offset)

def event (p : Placement) (row : Site) : Event :=
  instructionFetch (sizeBase p.code + BitVec.ofNat 64 row.offset) row.encoding.bytes.length ++
    (if row.offset = 0 then [⟨.read, p.input.base + 16, 8⟩]
     else if row.offset = 50 then [⟨.write, p.stackAt 80, 8⟩]
     else [])

def Step (p : Placement) (observed : Event) (m n : RegisterMachine) : Prop :=
  ∃ row : Site, atOffset row.offset = some row ∧
    m.regs.get? .PC = some (sizeBase p.code + BitVec.ofNat 64 row.offset) ∧
    retireFetched.run m = .ok (some row.instruction) n ∧ observed = event p row

theorem row_bound {row : Site} (located : atOffset row.offset = some row) : row.offset < 62 := by
  have bounded : ∀ x ∈ Snappy.CompressSize.RISCV64.sites, x.offset < 62 := by decide +kernel
  exact bounded row (List.mem_of_find?_eq_some located)

theorem Step.pc {p : Placement} {trace : Event} {m n : RegisterMachine} (valid : p.sizePC.valid)
    (step : Step p trace m n) : ∃ pc, m.regs.get? .PC = some pc ∧ p.sizePC.contains pc 1 := by
  obtain ⟨row, located, current, _, _⟩ := step
  refine ⟨_, current, ?_⟩
  exact containsOffset valid (by change row.offset + 1 ≤ 62; have bound := row_bound located; omega) (by decide)

theorem Step.deterministic {p : Placement} {a b : Event} {m l r : RegisterMachine}
    (left : Step p a m l) (right : Step p b m r) : l = r ∧ a = b := by
  obtain ⟨row, loc, pc, ran, rfl⟩ := left
  obtain ⟨other, otherLoc, otherPC, otherRan, rfl⟩ := right
  have result := EStateM.Result.ok.inj (ran.symm.trans otherRan)
  have eqPC := (BitVec.add_right_inj (sizeBase p.code)).mp (Option.some.inj (pc.symm.trans otherPC))
  have offsets : row.offset = other.offset := by
    have source := congrArg BitVec.toNat eqPC
    have h₁ := row_bound loc
    have h₂ := row_bound otherLoc
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : row.offset < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : other.offset < 2 ^ 64)] using source
  have rows := Option.some.inj (loc.symm.trans (offsets.symm ▸ otherLoc))
  exact ⟨result.2, congrArg (event p) rows⟩

end Size

inductive Step (raw : Encoder.Image) (p : Placement) (event : Event) (m n : RegisterMachine) : Prop where
  | wrapper : Encoder.Retirement wrapperImage p.code event m n → Step raw p event m n
  | sizing : Size.Step p event m n → Step raw p event m n
  | encoder : Encoder.Retirement raw (encoderBase p.code) event m n → Step raw p event m n

inductive Path (raw : Encoder.Image) (p : Placement) : List Event → RegisterMachine → RegisterMachine → Prop where
  | done (m) : Path raw p [] m m
  | next {event : Event} {trace : List Event} {m n final : RegisterMachine} :
      Step raw p event m n → Path raw p trace n final → Path raw p (event :: trace) m final

theorem Path.append {raw : Encoder.Image} {p : Placement} {first last : List Event}
    {m n final : RegisterMachine} (left : Path raw p first m n) (right : Path raw p last n final) :
    Path raw p (first ++ last) m final := by
  induction left with
  | done => exact right
  | next step _ ih => exact .next step (ih right)

theorem Path.wrapper {raw : Encoder.Image} {p : Placement} {trace : List Event} {m final : RegisterMachine}
    (path : Encoder.Path wrapperImage p.code trace m final) : Path raw p trace m final := by
  induction path with
  | done => exact .done _
  | next step _ ih => exact .next (.wrapper step) ih

theorem Path.encoder {raw : Encoder.Image} {p : Placement} {trace : List Event} {m final : RegisterMachine}
    (path : Encoder.Path raw (encoderBase p.code) trace m final) : Path raw p trace m final := by
  induction path with
  | done => exact .done _
  | next step _ ih => exact .next (.encoder step) ih

theorem Path.sizing {raw : Encoder.Image} {p : Placement} {m final : RegisterMachine}
    {rows : List Snappy.CompressSize.RISCV64.Site}
    (path : Snappy.CompressSize.RISCV64.FetchedRun (sizeBase p.code) m rows final)
    (located : ∀ row ∈ rows, Size.atOffset row.offset = some row) :
    Path raw p (rows.map (Size.event p)) m final := by
  induction rows generalizing m with
  | nil =>
    have same : m = final := path
    subst final
    exact .done _
  | cons row rest ih =>
    obtain ⟨next, pc, retired, tail⟩ := path
    exact .next (.sizing ⟨row, located row List.mem_cons_self, pc, retired, rfl⟩)
      (ih tail fun x inside => located x (List.mem_cons_of_mem _ inside))

structure CodeGeometry (raw : Encoder.Image) (p : Placement) : Prop where
  rawWellFormed : raw.WellFormed
  wrapperValid : p.wrapperPC.valid
  sizeValid : p.sizePC.valid
  rawValid : (p.rawPC raw).valid
  wrapSize : p.wrapperPC.disjoint p.sizePC
  wrapRaw : p.wrapperPC.disjoint (p.rawPC raw)
  sizeRaw : p.sizePC.disjoint (p.rawPC raw)

private theorem apart {a b : Region} {m : RegisterMachine} (different : a.disjoint b)
    (left : ∃ pc, m.regs.get? .PC = some pc ∧ a.contains pc 1)
    (right : ∃ pc, m.regs.get? .PC = some pc ∧ b.contains pc 1) : False := by
  obtain ⟨pc, eq, owned⟩ := left
  obtain ⟨other, selected, otherOwned⟩ := right
  have same := Option.some.inj (eq.symm.trans selected)
  exact separatedPoint different owned (same.symm ▸ otherOwned)

theorem Step.deterministic {raw : Encoder.Image} {p : Placement} {a b : Event}
    {m l r : RegisterMachine} (code : CodeGeometry raw p)
    (left : Step raw p a m l) (right : Step raw p b m r) : l = r ∧ a = b := by
  cases left with
  | wrapper x =>
    have here := x.pc wrapperImage_wellFormed code.wrapperValid
    cases right with
    | wrapper y => exact x.deterministic wrapperImage_wellFormed y
    | sizing y => exact False.elim (apart code.wrapSize here (y.pc code.sizeValid))
    | encoder y => exact False.elim (apart code.wrapRaw here (y.pc code.rawWellFormed code.rawValid))
  | sizing x =>
    have here := x.pc code.sizeValid
    cases right with
    | wrapper y => exact False.elim (apart code.wrapSize (y.pc wrapperImage_wellFormed code.wrapperValid) here)
    | sizing y => exact x.deterministic y
    | encoder y => exact False.elim (apart code.sizeRaw here (y.pc code.rawWellFormed code.rawValid))
  | encoder x =>
    have here := x.pc code.rawWellFormed code.rawValid
    cases right with
    | wrapper y => exact False.elim (apart code.wrapRaw (y.pc wrapperImage_wellFormed code.wrapperValid) here)
    | sizing y => exact False.elim (apart code.sizeRaw (y.pc code.sizeValid) here)
    | encoder y => exact x.deterministic code.rawWellFormed y

def Outside (raw : Encoder.Image) (p : Placement) (stop : Addr) : Prop :=
  ¬p.wrapperPC.contains stop 1 ∧ ¬p.sizePC.contains stop 1 ∧ ¬(p.rawPC raw).contains stop 1

theorem Step.outside {raw : Encoder.Image} {p : Placement} {stop : Addr} {event : Event}
    {m n : RegisterMachine} (code : CodeGeometry raw p) (outside : Outside raw p stop)
    (atStop : m.regs.get? .PC = some stop) (step : Step raw p event m n) : False := by
  cases step with
  | wrapper w =>
    obtain ⟨pc, found, within⟩ := w.pc wrapperImage_wellFormed code.wrapperValid
    exact outside.1 (Option.some.inj (found.symm.trans atStop) ▸ within)
  | sizing w =>
    obtain ⟨pc, found, within⟩ := w.pc code.sizeValid
    exact outside.2.1 (Option.some.inj (found.symm.trans atStop) ▸ within)
  | encoder w =>
    obtain ⟨pc, found, within⟩ := w.pc code.rawWellFormed code.rawValid
    exact outside.2.2 (Option.some.inj (found.symm.trans atStop) ▸ within)

theorem Path.deterministic {raw : Encoder.Image} {p : Placement} {stop : Addr}
    {a b : List Event} {m l r : RegisterMachine} (code : CodeGeometry raw p) (outside : Outside raw p stop)
    (left : Path raw p a m l) (right : Path raw p b m r)
    (endLeft : l.regs.get? .PC = some stop) (endRight : r.regs.get? .PC = some stop) :
    l = r ∧ a = b := by
  induction left generalizing b with
  | done =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | next step _ => exact False.elim (step.outside code outside endLeft)
  | next step _ ih =>
    cases right with
    | done => exact False.elim (step.outside code outside endRight)
    | next other tail =>
      obtain ⟨same, row⟩ := step.deterministic code other
      cases same
      obtain ⟨finish, trace⟩ := ih tail endLeft
      exact ⟨finish, by rw [row, trace]⟩

end Snappy.Compress.RISCV64
