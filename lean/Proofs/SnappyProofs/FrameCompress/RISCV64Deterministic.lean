import SnappyProofs.FrameCompress.RISCV64Expected
import SnappyProofs.Compress.RISCV64Retirement

noncomputable section

namespace Snappy.FrameCompress.RISCV64
open Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event Region containsOffset separatedPoint)

private theorem codeFits {start : Invocation} (entry : Entry rawImage start) :
    start.place.wrapperPC.valid ∧ (start.place.rawPC rawImage).valid ∧ start.place.crcPC.valid := by
  have wrapper := entry.native start.place.wrapperCode (by simp [Placement.executable])
  have raw := entry.native (start.place.rawCode rawImage) (by simp [Placement.executable])
  have crc := entry.native start.place.crcCode (by simp [Placement.executable])
  unfold NativeExtent at *
  unfold Region.valid
  change start.place.code.toNat + 464 ≤ 2 ^ 56 at wrapper
  change (blockBase start.place.code).toNat + 1058 ≤ 2 ^ 56 at raw
  change (crcBase start.place.code).toNat + 100 ≤ 2 ^ 56 at crc
  exact ⟨by change start.place.code.toNat + 462 ≤ 2 ^ 64; omega,
    by change (blockBase start.place.code).toNat + 1056 ≤ 2 ^ 64; omega,
    by change (crcBase start.place.code).toNat + 98 ≤ 2 ^ 64; omega⟩

private def PCIn (region : Region) (m : RegisterMachine) : Prop :=
  ∃ pc, m.regs.get? .PC = some pc ∧ region.contains pc 1

private theorem wrapperFits {site : Site} (known : siteAt site.offset = some site) : site.offset + 1 ≤ 462 := by
  have limit := siteFits _ (List.mem_of_find?_eq_some known)
  have width : 0 < site.encoding.bytes.length := by
    cases site.encoding
    · change 0 < 2; decide
    · change 0 < 4; decide
  omega

private theorem wrapperPC {p : Placement} {event : Event} {m after : RegisterMachine}
    (valid : p.wrapperPC.valid) (executes : WrapperStep p.code event m after) : PCIn p.wrapperPC m := by
  obtain ⟨view, row, known, regs, pc, _, _⟩ := executes
  refine ⟨view.pc, regs.pc, ?_⟩
  rw [pc]
  exact containsOffset valid (wrapperFits known) (by decide)

private theorem rawWellFormed : rawImage.WellFormed := by
  refine ⟨by decide, ?_⟩
  intro row member
  have fits := (Snappy.CompressBlock.RISCV64.site_fits member).2
  have size : 0 < row.encoding.bytes.length := by
    cases row.encoding
    · change 0 < 2; decide
    · change 0 < 4; decide
  change row.offset < 1056
  omega

private theorem crcFits {site : Site} (member : site ∈ Snappy.Crc32c.RISCV64.sites) : site.offset < 98 := by
  let sites := Snappy.Crc32c.RISCV64.sites
  have checked : ∀ j : Fin sites.length, sites[j.val].offset < 98 := by decide +kernel
  obtain ⟨j, bound, same⟩ := List.getElem_of_mem member
  exact same ▸ checked ⟨j, bound⟩

private theorem crcPC {p : Placement} {event : Event} {m after : RegisterMachine}
    (valid : p.crcPC.valid) (executes : ChecksumStep (crcBase p.code) event m after) : PCIn p.crcPC m := by
  obtain ⟨site, member, pc, _, _⟩ := executes
  exact ⟨_, pc, containsOffset valid (by change site.offset + 1 ≤ 98; have := crcFits member; omega) (by decide)⟩

private theorem noOverlap {a b : Region} {m : RegisterMachine}
    (apart : a.disjoint b) (first : PCIn a m) (second : PCIn b m) : False := by
  obtain ⟨pc, state, atA⟩ := first
  obtain ⟨other, same, atB⟩ := second
  exact separatedPoint apart atA ((Option.some.inj (state.symm.trans same)).symm ▸ atB)

private theorem equalOffset {base : Addr} {a b : Nat} (left : a < 2 ^ 64) (right : b < 2 ^ 64)
    (equal : base + BitVec.ofNat 64 a = base + BitVec.ofNat 64 b) : a = b := by
  have words := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp equal)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right] using words

private theorem wrapperUnique {base : Addr} {a b : Event} {m x y : RegisterMachine}
    (first : WrapperStep base a m x) (second : WrapperStep base b m y) : x = y ∧ a = b := by
  obtain ⟨u, rowA, siteA, regsA, pcA, executedA, rfl⟩ := first
  obtain ⟨v, rowB, siteB, regsB, pcB, executedB, rfl⟩ := second
  have current := Option.some.inj (regsA.pc.symm.trans regsB.pc)
  have offset := equalOffset (by have := wrapperFits siteA; omega) (by have := wrapperFits siteB; omega)
    (pcA.symm.trans (current.trans pcB))
  have equal := Option.some.inj (siteA.symm.trans (offset.symm ▸ siteB))
  subst rowB
  have registers (r : Reg) := Option.some.inj ((regsA.gprs r).symm.trans (regsB.gprs r))
  have data := Encoder.data_agree u v registers rowA.instruction
  exact ⟨(EStateM.Result.ok.inj (executedA.symm.trans executedB)).2, by simp only [wrapperObserved, current, data]⟩

private theorem crcUnique {base : Addr} {a b : Event} {m x y : RegisterMachine}
    (first : ChecksumStep base a m x) (second : ChecksumStep base b m y) : x = y ∧ a = b := by
  obtain ⟨rowA, knownA, pcA, executedA, rfl⟩ := first
  obtain ⟨rowB, knownB, pcB, executedB, rfl⟩ := second
  have offset := equalOffset (by have := crcFits knownA; omega) (by have := crcFits knownB; omega)
    (Option.some.inj (pcA.symm.trans pcB))
  obtain ⟨i, hi, memberA⟩ := List.getElem_of_mem knownA
  obtain ⟨j, hj, memberB⟩ := List.getElem_of_mem knownB
  have distinct : (Snappy.Crc32c.RISCV64.sites.map Site.offset).Nodup := by decide +kernel
  have hA : i < (Snappy.Crc32c.RISCV64.sites.map Site.offset).length := by simpa only [List.length_map] using hi
  have hB : j < (Snappy.Crc32c.RISCV64.sites.map Site.offset).length := by simpa only [List.length_map] using hj
  have equal : (Snappy.Crc32c.RISCV64.sites.map Site.offset)[i]'hA =
      (Snappy.Crc32c.RISCV64.sites.map Site.offset)[j]'hB := by rw [List.getElem_map, List.getElem_map, memberA, memberB, offset]
  have index := distinct.eq_of_getElem_eq hA hB equal
  subst j
  have same := memberA.symm.trans memberB
  exact ⟨(EStateM.Result.ok.inj (executedA.symm.trans executedB)).2, by rw [same]⟩

theorem Retires.deterministic {start : Invocation} {a b : Event} {m x y : RegisterMachine}
    (entry : Entry rawImage start) (first : Retires start.place.code a m x) (second : Retires start.place.code b m y) :
    x = y ∧ a = b := by
  obtain ⟨wrapMem, blockMem, crcMem⟩ := codeFits entry
  have sep := List.pairwise_cons.mp entry.separate
  have tail := List.pairwise_cons.mp sep.2
  have wb := sep.1 (start.place.rawPC rawImage) (by simp)
  have wc := sep.1 start.place.crcPC (by simp)
  have cb := tail.1 (start.place.rawPC rawImage) (by simp)
  cases first with
  | wrapper u => cases second with
    | wrapper v => exact wrapperUnique u v
    | block v => exact False.elim (noOverlap wb (wrapperPC wrapMem u) (v.pc rawWellFormed blockMem))
    | checksum v => exact False.elim (noOverlap wc (wrapperPC wrapMem u) (crcPC crcMem v))
  | block u => cases second with
    | wrapper v => exact False.elim (noOverlap wb (wrapperPC wrapMem v) (u.pc rawWellFormed blockMem))
    | block v => exact u.deterministic rawWellFormed v
    | checksum v => exact False.elim (noOverlap cb (crcPC crcMem v) (u.pc rawWellFormed blockMem))
  | checksum u => cases second with
    | wrapper v => exact False.elim (noOverlap wc (wrapperPC wrapMem v) (crcPC crcMem u))
    | block v => exact False.elim (noOverlap cb (crcPC crcMem u) (v.pc rawWellFormed blockMem))
    | checksum v => exact crcUnique u v

theorem Retires.beforeLink {start : Invocation} (entry : Entry rawImage start)
    {m after : RegisterMachine} {a : Event} (step : Retires start.place.code a m after) :
    m.regs.get? .PC ≠ some (start.view.reg 1) := by
  obtain ⟨wrapMem, blockMem, crcMem⟩ := codeFits entry
  intro link
  have conflict (r : Region) (member : r ∈ start.place.executable rawImage) (whereAt : PCIn r m) : False := by
    obtain ⟨current, pcEq, inside⟩ := whereAt
    exact entry.continuation.2.1 r member (Option.some.inj (pcEq.symm.trans link) ▸ inside)
  have wider {r q : Region} (same : r.base = q.base) (size : r.size ≤ q.size) (current : PCIn r m) : PCIn q m := by
    obtain ⟨addr, position, small⟩ := current
    refine ⟨addr, position, ?_⟩
    unfold Region.contains at small ⊢
    rw [← same]
    exact ⟨small.1, by have := small.2; omega⟩
  cases step with
  | wrapper native =>
    exact conflict start.place.wrapperCode (by simp [Placement.executable])
      (wider (r := start.place.wrapperPC) (q := start.place.wrapperCode) rfl (by change 462 ≤ 464; decide) (wrapperPC wrapMem native))
  | block leaf =>
    exact conflict (start.place.rawCode rawImage) (by simp [Placement.executable])
      (wider (r := start.place.rawPC rawImage) (q := start.place.rawCode rawImage) rfl (by change 1056 ≤ 1058; decide) (leaf.pc rawWellFormed blockMem))
  | checksum leaf =>
    exact conflict start.place.crcCode (by simp [Placement.executable])
      (wider (r := start.place.crcPC) (q := start.place.crcCode) rfl (by change 98 ≤ 100; decide) (crcPC crcMem leaf))

theorem Path.complete {start : Invocation} (entry : Entry rawImage start)
    {before after : RegisterMachine} {trace : List Event} (run : Path start.place.code trace before after)
    (beforeLink : before.regs.get? .PC ≠ some (start.view.reg 1))
    (endAtLink : after.regs.get? .PC = some (start.view.reg 1)) :
    Complete start.place.code (start.view.reg 1) trace before after := by
  induction run with
  | done => exact False.elim (beforeLink endAtLink)
  | step executes tail ih =>
    cases tail with
    | done => exact .last executes endAtLink
    | step next rest => exact .step executes (next.beforeLink entry) (ih (next.beforeLink entry) endAtLink)

theorem Complete.deterministic {start : Invocation} (entry : Entry rawImage start)
    {before after₁ after₂ : RegisterMachine} {a b : List Event}
    (one : Complete start.place.code (start.view.reg 1) a before after₁)
    (two : Complete start.place.code (start.view.reg 1) b before after₂) :
    after₁ = after₂ ∧ a = b := by
  induction one generalizing after₂ b with
  | last first atLink =>
    cases two with
    | last following _ =>
      obtain ⟨rfl, rfl⟩ := first.deterministic entry following
      exact ⟨rfl,rfl⟩
    | step following earlier _ =>
      obtain ⟨rfl, _⟩ := first.deterministic entry following
      exact False.elim (earlier atLink)
  | step first earlier _ ih =>
    cases two with
    | last following atLink =>
      obtain ⟨rfl, _⟩ := first.deterministic entry following
      exact False.elim (earlier atLink)
    | step following _ tail =>
      obtain ⟨rfl, rfl⟩ := first.deterministic entry following
      obtain ⟨out, same⟩ := ih tail
      exact ⟨out, congrArg (List.cons _) same⟩

end Snappy.FrameCompress.RISCV64
