import SnappyProofs.GetUncompressedLength.RISCV64Fetched
import SnappyProofs.GetUncompressedLength.RISCV64Stack
import SnappyProofs.ReadLength.RISCV64Deterministic
import SnappyProofs.ReadLength.RISCV64Footprint

noncomputable section

namespace Snappy.GetUncompressedLength.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event Region containsOffset instructionFetch)

def siteAt (offset : Nat) : Option Site := sites.find? fun site => site.1 == offset

private def dataAt (register : Reg → Addr) : instruction → Event
  | .C_LDSP (slot, _) => [⟨.read, register 2 + (stackImmediate slot).signExtend 64, 8⟩]
  | .C_SDSP (slot, _) => [⟨.write, register 2 + (stackImmediate slot).signExtend 64, 8⟩]
  | .LOAD (offset, .Regidx base, _, _, bytes) => [⟨.read, register base + offset.signExtend 64, bytes.toNat⟩]
  | .STORE (offset, _, .Regidx base, bytes) => [⟨.write, register base + offset.signExtend 64, bytes.toNat⟩]
  | _ => []

def wrapperData (s : CPU) (ins : instruction) : Event := dataAt s.reg ins

theorem wrapperData_agree (s v : CPU) (regs : ∀ r : Reg, s.reg r = v.reg r) (ins : instruction) :
    wrapperData s ins = wrapperData v ins := congrArg (fun view => dataAt view ins) (funext regs)

def observed (s : CPU) (site : Site) : Event :=
  instructionFetch s.pc site.2.1.bytes.length ++ wrapperData s site.2.2

def WrapperStep (base : Addr) (event : Event) (m final : RegisterMachine) : Prop :=
  ∃ (s : CPU) (site : Site), siteAt site.1 = some site ∧ RegistersAgree m s ∧
    s.pc = base + BitVec.ofNat 64 site.1 ∧ retireFetched.run m = .ok (some site.2.2) final ∧
    event = observed s site

inductive Step (base callee : Addr) (event : Event) (m final : RegisterMachine) : Prop where
  | wrapper : WrapperStep base event m final → Step base callee event m final
  | reader : Snappy.ReadLength.RISCV64.Retirement callee event m final → Step base callee event m final

def Path (base callee : Addr) : List Event → RegisterMachine → RegisterMachine → Prop
  | [], m, final => m = final
  | event :: tail, m, final => ∃ next, Step base callee event m next ∧ Path base callee tail next final

theorem Path.empty (base callee : Addr) (m : RegisterMachine) : Path base callee [] m m := rfl

theorem Path.step {base callee : Addr} {event : Event} {events : List Event} {m n final : RegisterMachine}
    (first : Step base callee event m n) (rest : Path base callee events n final) :
    Path base callee (event :: events) m final := ⟨n, first, rest⟩

theorem Path.append {base callee : Addr} {a b : List Event} {m n final : RegisterMachine}
    (head : Path base callee a m n) (tail : Path base callee b n final) : Path base callee (a ++ b) m final := by
  induction a generalizing m with
  | nil => exact (show m = n from head).symm ▸ tail
  | cons _ rest ih =>
    obtain ⟨next, step, path⟩ := head
    exact .step step (ih path)

theorem linkReader {base callee : Addr} {events : List Event} {m final : RegisterMachine}
    (path : Snappy.ReadLength.RISCV64.FetchedPath callee events m final) : Path base callee events m final := by
  induction events generalizing m with
  | nil => exact path
  | cons _ rest ih =>
    obtain ⟨next, step, path⟩ := path
    exact Path.step (.reader step) (ih path)

def CodeRegion (base : Addr) : Region := ⟨base, 76⟩

structure CodeGeometry (base callee : Addr) : Prop where
  outer : (CodeRegion base).valid
  inner : (CodeRegion callee).valid
  apart : (CodeRegion base).disjoint (CodeRegion callee)

private theorem wrapperSiteFits {site : Site} (known : siteAt site.1 = some site) : site.1 < 76 := by
  have member := List.mem_of_find?_eq_some known
  have bound := siteFits site member
  omega

private theorem codeLocation {base pc : Addr} (valid : (CodeRegion base).valid) {offset : Nat}
    (fits : offset < 76) (placed : pc = base + BitVec.ofNat 64 offset) : (CodeRegion base).contains pc 1 := by
  rw [placed]
  exact containsOffset valid (by change offset + 1 ≤ 76; omega) (by decide)

private theorem readerLocation {base : Addr} {site : Snappy.ReadLength.RISCV64.ReviewedSite} {pc : Addr}
    (valid : (CodeRegion base).valid) (member : site ∈ Snappy.ReadLength.RISCV64.reviewedSites)
    (placed : pc = base + BitVec.ofNat 64 site.1) : (CodeRegion base).contains pc 1 := by
  have fits := Snappy.ReadLength.RISCV64.siteFits _ (Snappy.ReadLength.RISCV64.reviewedEncoding member)
  exact codeLocation valid (by omega) placed

private theorem noInteriorOverlap {base callee : Addr} (geometry : CodeGeometry base callee) {pc : Addr}
    (left : (CodeRegion base).contains pc 1) (right : (CodeRegion callee).contains pc 1) : False := by
  have apart := geometry.apart
  unfold Region.disjoint at apart
  change base.toNat ≤ pc.toNat ∧ pc.toNat + 1 ≤ base.toNat + 76 at left
  change callee.toNat ≤ pc.toNat ∧ pc.toNat + 1 ≤ callee.toNat + 76 at right
  dsimp [CodeRegion] at apart
  rcases apart with leftEmpty | rightEmpty | first | second <;> omega

private theorem WrapperStep.unique {base : Addr} {a b : Event} {m left right : RegisterMachine}
    (first : WrapperStep base a m left) (second : WrapperStep base b m right) : left = right ∧ a = b := by
  obtain ⟨s, site, checked, view, pc, retired, rfl⟩ := first
  obtain ⟨v, other, checkedOther, viewOther, pcOther, retiredOther, rfl⟩ := second
  have packet := EStateM.Result.ok.inj (retired.symm.trans retiredOther)
  have samePC := Option.some.inj (view.pc.symm.trans viewOther.pc)
  have sameAddress := (BitVec.add_right_inj base).mp (pc.symm.trans (samePC.trans pcOther))
  have small := wrapperSiteFits checked
  have smallOther := wrapperSiteFits checkedOther
  have sameOffset : site.1 = other.1 := by
    have bits := congrArg BitVec.toNat sameAddress
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : site.1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : other.1 < 2 ^ 64)] using bits
  have same := Option.some.inj (checked.symm.trans (sameOffset.symm ▸ checkedOther))
  subst other
  have data := wrapperData_agree s v (fun r => Option.some.inj ((view.gprs r).symm.trans (viewOther.gprs r))) site.2.2
  exact ⟨packet.2, by simp only [observed, samePC, data]⟩

private theorem distinctFunctions {base callee : Addr} {m left right : RegisterMachine} {a b : Event}
    (geometry : CodeGeometry base callee) (wrapper : WrapperStep base a m left)
    (reader : Snappy.ReadLength.RISCV64.Retirement callee b m right) : False := by
  obtain ⟨s, site, checked, view, pc, _⟩ := wrapper
  obtain ⟨v, other, member, viewOther, pcOther, _⟩ := reader
  have same := Option.some.inj (view.pc.symm.trans viewOther.pc)
  exact noInteriorOverlap geometry (codeLocation geometry.outer (wrapperSiteFits checked) pc)
    (readerLocation geometry.inner member (same.trans pcOther))

theorem Step.unique {base callee : Addr} {m left right : RegisterMachine} {a b : Event}
    (geometry : CodeGeometry base callee) (first : Step base callee a m left)
    (second : Step base callee b m right) : left = right ∧ a = b := by
  cases first with
  | wrapper outer =>
    cases second with
    | wrapper alsoOuter => exact outer.unique alsoOuter
    | reader inner => exact False.elim (distinctFunctions geometry outer inner)
  | reader inner =>
    cases second with
    | wrapper outer => exact False.elim (distinctFunctions geometry outer inner)
    | reader alsoInner => exact inner.deterministic alsoInner

private theorem noStep {base callee pc : Addr} {m t : RegisterMachine} {event : Event}
    (geometry : CodeGeometry base callee) (actual : m.regs.get? .PC = some pc)
    (outsideOuter : ¬(CodeRegion base).contains pc 1) (outsideInner : ¬(CodeRegion callee).contains pc 1) :
    ¬ Step base callee event m t := by
  intro executed
  cases executed with
  | wrapper retired =>
    obtain ⟨s, site, known, view, pcEq, _⟩ := retired
    exact outsideOuter (codeLocation geometry.outer (wrapperSiteFits known)
      ((Option.some.inj (actual.symm.trans view.pc)).trans pcEq))
  | reader retired =>
    obtain ⟨s, site, known, view, pcEq, _⟩ := retired
    exact outsideInner (readerLocation geometry.inner known ((Option.some.inj (actual.symm.trans view.pc)).trans pcEq))

theorem Path.unique {base callee pc : Addr} {a b : List Event} {m left right : RegisterMachine}
    (geometry : CodeGeometry base callee) (first : Path base callee a m left) (second : Path base callee b m right)
    (leftPC : left.regs.get? .PC = some pc) (rightPC : right.regs.get? .PC = some pc)
    (outsideOuter : ¬(CodeRegion base).contains pc 1) (outsideInner : ¬(CodeRegion callee).contains pc 1) :
    left = right ∧ a = b := by
  induction a generalizing m b with
  | nil =>
    have done : m = left := first
    subst m
    cases b with
    | nil => exact ⟨second, rfl⟩
    | cons event rest =>
      obtain ⟨_, step, _⟩ := second
      exact False.elim (noStep geometry leftPC outsideOuter outsideInner step)
  | cons event rest ih =>
    cases b with
    | nil =>
      have done : m = right := second
      subst m
      obtain ⟨_, step, _⟩ := first
      exact False.elim (noStep geometry rightPC outsideOuter outsideInner step)
    | cons other restOther =>
      obtain ⟨next, step, tail⟩ := first
      obtain ⟨nextOther, stepOther, tailOther⟩ := second
      obtain ⟨rfl, rfl⟩ := step.unique geometry stepOther
      obtain ⟨final, traces⟩ := ih tail tailOther
      exact ⟨final, congrArg (List.cons _) traces⟩

end Snappy.GetUncompressedLength.RISCV64
