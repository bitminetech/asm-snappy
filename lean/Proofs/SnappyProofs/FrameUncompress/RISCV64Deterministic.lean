import SnappyProofs.FrameUncompress.RISCV64Entry

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event Region containsOffset separatedPoint)

private theorem codeFits {start : Invocation} (entry : Entry start) :
    start.place.wrapperCode.valid ∧ start.place.readerCode.valid ∧ start.place.blockCode.valid ∧ start.place.crcCode.valid := by
  have wrapper := entry.mapped ⟨start.place.code, 500⟩ (by simp [Placement.executable])
  have reader := entry.mapped ⟨readerBase start.place.code, 76⟩ (by simp [Placement.executable])
  have block := entry.mapped ⟨blockBase start.place.code, 304⟩ (by simp [Placement.executable])
  have crc := entry.mapped ⟨crcBase start.place.code, 100⟩ (by simp [Placement.executable])
  unfold Region.valid at wrapper reader block crc ⊢
  simp only [Placement.wrapperCode, Placement.readerCode, Placement.blockCode, Placement.crcCode] at *
  exact ⟨by omega, by omega, by omega, by omega⟩

private def PCIn (region : Region) (m : RegisterMachine) : Prop :=
  ∃ pc, m.regs.get? .PC = some pc ∧ region.contains pc 1

private theorem wrapperFits {site : Site} (known : siteAt site.offset = some site) : site.offset + 1 ≤ 498 := by
  have limit := siteFits _ (List.mem_of_find?_eq_some known)
  have width : 0 < site.encoding.bytes.length := by
    cases site.encoding
    · change 0 < 2; decide
    · change 0 < 4; decide
  omega

private theorem wrapperPC {p : Placement} {event : Event} {m after : RegisterMachine}
    (valid : p.wrapperCode.valid) (executes : WrapperStep p.code event m after) : PCIn p.wrapperCode m := by
  obtain ⟨view, row, known, regs, pc, _, _⟩ := executes
  refine ⟨view.pc, regs.pc, ?_⟩
  rw [pc]
  exact containsOffset valid (wrapperFits known) (by decide)

private theorem readerPC {p : Placement} {event : Event} {m after : RegisterMachine}
    (valid : p.readerCode.valid) (executes : Snappy.ReadLength.RISCV64.Retirement (readerBase p.code) event m after) :
    PCIn p.readerCode m := by
  obtain ⟨view, row, member, regs, pc, _, _⟩ := executes
  refine ⟨view.pc, regs.pc, ?_⟩
  rw [pc]
  have bounds := Snappy.ReadLength.RISCV64.siteFits _ (Snappy.ReadLength.RISCV64.reviewedEncoding member)
  change row.1 + row.2.1.width ≤ 74 at bounds
  have width : 0 < row.2.1.width := by
    cases row.2.1
    · change 0 < 2; decide
    · change 0 < 4; decide
  exact containsOffset valid (by change row.1 + 1 ≤ 74; omega) (by decide)

private theorem blockPC {p : Placement} {event : Event} {m after : RegisterMachine}
    (valid : p.blockCode.valid) (executes : Snappy.UncompressBlock.RISCV64.Retirement (blockBase p.code) event m after) :
    PCIn p.blockCode m := by
  obtain ⟨view, row, member, regs, pc, _, _⟩ := executes
  refine ⟨view.pc, regs.pc, ?_⟩
  rw [pc]
  have limit := Snappy.UncompressBlock.RISCV64.site_offset_lt member
  exact containsOffset valid (by change row.1 + 1 ≤ 302; omega) (by decide)

private theorem crcFits {site : Site} (member : site ∈ Snappy.Crc32c.RISCV64.sites) : site.offset < 98 := by
  let sites := Snappy.Crc32c.RISCV64.sites
  have checked : ∀ j : Fin sites.length, sites[j.val].offset < 98 := by decide +kernel
  obtain ⟨j, bound, same⟩ := List.getElem_of_mem member
  exact same ▸ checked ⟨j, bound⟩

private theorem crcPC {p : Placement} {event : Event} {m after : RegisterMachine}
    (valid : p.crcCode.valid) (executes : ChecksumStep (crcBase p.code) event m after) : PCIn p.crcCode m := by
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
  have data := Snappy.GetUncompressedLength.RISCV64.wrapperData_agree u v registers rowA.instruction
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
    (entry : Entry start) (first : Retires start.place.code a m x) (second : Retires start.place.code b m y) :
    x = y ∧ a = b := by
  obtain ⟨wrapMem, readMem, blockMem, crcMem⟩ := codeFits entry
  have afterWrapper := List.pairwise_cons.mp entry.codeSeparate
  have afterReader := List.pairwise_cons.mp afterWrapper.2
  have afterBlock := List.pairwise_cons.mp afterReader.2
  have wr := afterWrapper.1 start.place.readerCode (by simp)
  have wb := afterWrapper.1 start.place.blockCode (by simp)
  have wc := afterWrapper.1 start.place.crcCode (by simp)
  have rb := afterReader.1 start.place.blockCode (by simp)
  have rc := afterReader.1 start.place.crcCode (by simp)
  have bc := afterBlock.1 start.place.crcCode (by simp)
  cases first with
  | wrapper u => cases second with
    | wrapper v => exact wrapperUnique u v
    | reader v => exact False.elim (noOverlap wr (wrapperPC wrapMem u) (readerPC readMem v))
    | block v => exact False.elim (noOverlap wb (wrapperPC wrapMem u) (blockPC blockMem v))
    | checksum v => exact False.elim (noOverlap wc (wrapperPC wrapMem u) (crcPC crcMem v))
  | reader u => cases second with
    | wrapper v => exact False.elim (noOverlap wr (wrapperPC wrapMem v) (readerPC readMem u))
    | reader v => exact u.deterministic v
    | block v => exact False.elim (noOverlap rb (readerPC readMem u) (blockPC blockMem v))
    | checksum v => exact False.elim (noOverlap rc (readerPC readMem u) (crcPC crcMem v))
  | block u => cases second with
    | wrapper v => exact False.elim (noOverlap wb (wrapperPC wrapMem v) (blockPC blockMem u))
    | reader v => exact False.elim (noOverlap rb (readerPC readMem v) (blockPC blockMem u))
    | block v => exact u.deterministic v
    | checksum v => exact False.elim (noOverlap bc (blockPC blockMem u) (crcPC crcMem v))
  | checksum u => cases second with
    | wrapper v => exact False.elim (noOverlap wc (wrapperPC wrapMem v) (crcPC crcMem u))
    | reader v => exact False.elim (noOverlap rc (readerPC readMem v) (crcPC crcMem u))
    | block v => exact False.elim (noOverlap bc (blockPC blockMem v) (crcPC crcMem u))
    | checksum v => exact crcUnique u v

private theorem outsideCode {start : Invocation} (entry : Entry start) {pc : Addr} {m after : RegisterMachine} {a : Event}
    (outside : ¬Within start.place.codeRegions pc 1) (atPC : m.regs.get? .PC = some pc)
    (step : Retires start.place.code a m after) : False := by
  obtain ⟨wrapMem, readMem, blockMem, crcMem⟩ := codeFits entry
  have conflict (r : Region) (member : r ∈ start.place.codeRegions) (location : PCIn r m) : False := by
    obtain ⟨current, pcEq, inside⟩ := location
    have equal := Option.some.inj (pcEq.symm.trans atPC)
    exact outside ⟨r, member, equal ▸ inside⟩
  cases step with
  | wrapper native => exact conflict _ (by simp [Placement.codeRegions]) (wrapperPC wrapMem native)
  | reader leaf => exact conflict _ (by simp [Placement.codeRegions]) (readerPC readMem leaf)
  | block leaf => exact conflict _ (by simp [Placement.codeRegions]) (blockPC blockMem leaf)
  | checksum leaf => exact conflict _ (by simp [Placement.codeRegions]) (crcPC crcMem leaf)

theorem Path.unique {start : Invocation} (entry : Entry start) {pc : Addr} (outside : ¬Within start.place.codeRegions pc 1)
    {before left right : RegisterMachine} {a b : List Event} (first : Path start.place.code a before left)
    (second : Path start.place.code b before right) (stopA : left.regs.get? .PC = some pc)
    (stopB : right.regs.get? .PC = some pc) : left = right ∧ a = b := by
  induction first generalizing right b with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | step executes _ => exact False.elim (outsideCode entry outside stopA executes)
  | step executes _ ih =>
    cases second with
    | done => exact False.elim (outsideCode entry outside stopB executes)
    | step other rest =>
      obtain ⟨rfl, rfl⟩ := executes.deterministic entry other
      obtain ⟨state, trace⟩ := ih rest stopA stopB
      exact ⟨state, congrArg (List.cons _) trace⟩

theorem Runs.deterministic {start first second : Invocation} {n m : Nat} {a b : List Event}
    (entry : Entry start) (runA : Runs start first n a) (runB : Runs start second m b) :
    first.machine = second.machine ∧ n = m ∧ a = b := by
  obtain ⟨_, countA, endA, regsA, _, pathA⟩ := runA
  obtain ⟨_, countB, endB, regsB, _, pathB⟩ := runB
  have pcA := regsA.pc
  have pcB := regsB.pc
  rw [endA] at pcA
  rw [endB] at pcB
  obtain ⟨state, trace⟩ := pathA.unique entry entry.linkOutside pathB pcA pcB
  exact ⟨state, countA.trans ((congrArg List.length trace).trans countB.symm), trace⟩

end Snappy.FrameUncompress.RISCV64
