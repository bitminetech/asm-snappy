import SnappyProofs.FrameUncompress.X86_64Entry
import SnappyProofs.GetUncompressedLength.X86_64Image

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region Site containsOffset distinctAddresses)

theorem lowCanonical (value : Val) (bound : value.toNat < 2 ^ 47) : canonical value = true := by
  have hi : (value >>> 47).toNat = 0 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt bound
  have zero : value >>> 47 = 0#64 := BitVec.eq_of_toNat_eq hi
  simp [canonical, zero]

theorem mappedOffset {r : Region} (mapped : r.base.toNat + r.size ≤ 2 ^ 47) {i : Nat} (inside : i < r.size) :
    (r.base + BitVec.ofNat 64 i).toNat = r.base.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + i < 2 ^ 64)]

theorem mappedValid {r : Region} (mapped : r.base.toNat + r.size ≤ 2 ^ 47) : r.valid := by
  refine ⟨by omega, fun i within => lowCanonical _ ?_⟩
  rw [mappedOffset mapped within]
  omega

theorem Entry.codeValid {start : Invocation} (entry : Entry start) {r : Region} (range : r ∈ start.place.codeRegions) :
    r.valid := mappedValid (entry.mapped r (List.mem_append_left _ (List.mem_append_left _ range)))

private theorem sitePC {α : Type} (offset : α → Nat) {pc base : Val} {sites : List α} {site : α}
    (located : sites.find? (fun loc => offset loc == (pc - base).toNat) = some site) :
    pc = base + BitVec.ofNat 64 (offset site) := by
  have selected := List.find?_some located
  change (offset site == (pc - base).toNat) = true at selected
  rw [beq_iff_eq.mp selected, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem wrapperPC {base : Val} {cpu : Cpu} {site : Site}
    (valid : (⟨base, 567⟩ : Region).valid) (fetched : fetch base cpu = some site) :
    (⟨base, 567⟩ : Region).contains cpu.rip 1 := by
  unfold fetch at fetched
  cases located : siteAt (cpu.rip - base).toNat with
  | none => rw [located] at fetched; cases fetched
  | some current =>
    have h := siteFits current (List.mem_of_find?_eq_some located)
    rw [sitePC Site.offset located]
    exact containsOffset valid (by change current.offset + 1 ≤ 567; omega) (by decide)

private theorem blockPC {base : Val} {cpu : Cpu} {site : Snappy.UncompressBlock.X86_64.Site}
    (valid : (⟨base, 385⟩ : Region).valid) (fetched : Snappy.UncompressBlock.X86_64.fetch base cpu = some site) :
    (⟨base, 385⟩ : Region).contains cpu.rip 1 := by
  unfold Snappy.UncompressBlock.X86_64.fetch at fetched
  cases located : Snappy.UncompressBlock.X86_64.siteAt (cpu.rip - base).toNat with
  | none => rw [located] at fetched; cases fetched
  | some current =>
    have member := List.mem_of_find?_eq_some located
    have width := Snappy.UncompressBlock.X86_64.site_within member
    have positive : ∀ candidate ∈ Snappy.UncompressBlock.X86_64.sites, 0 < candidate.bytes.length := by decide +kernel
    rw [sitePC Snappy.UncompressBlock.X86_64.Site.offset located]
    exact containsOffset valid (by change current.offset + 1 ≤ 385; have := positive current member; omega) (by decide)

private theorem crcPC {base : Val} {cpu : Cpu} {site : Snappy.Crc32c.X86_64.Site}
    (valid : (⟨base, 68⟩ : Region).valid) (fetched : Snappy.Crc32c.X86_64.fetch base cpu = some site) :
    (⟨base, 68⟩ : Region).contains cpu.rip 1 := by
  unfold Snappy.Crc32c.X86_64.fetch at fetched
  cases located : Snappy.Crc32c.X86_64.siteAt (cpu.rip - base).toNat with
  | none => rw [located] at fetched; cases fetched
  | some current =>
    have checked : ∀ candidate ∈ Snappy.Crc32c.X86_64.sites, candidate.offset + 1 ≤ 68 := by decide +kernel
    rw [sitePC Snappy.Crc32c.X86_64.Site.offset located]
    exact containsOffset valid (checked _ (List.mem_of_find?_eq_some located)) (by decide)

private theorem fetchMissing {α : Type} {probe : Option α} {r : Region} {pc : Val}
    (outside : ¬r.contains pc 1) (inside : ∀ value, probe = some value → r.contains pc 1) : probe = none := by
  cases h : probe with
  | none => rfl
  | some value => exact False.elim (outside (inside value h))

theorem outsideCode {start : Invocation} (entry : Entry start) {cpu : Cpu}
    (outside : ∀ r ∈ start.place.codeRegions, ¬r.contains cpu.rip 1) : linkedFetch start.place.code cpu = none := by
  have wrapper := fetchMissing (outside start.place.wrapperCode (by simp [Placement.codeRegions]))
    (fun _ => wrapperPC (entry.codeValid (r := start.place.wrapperCode) (by simp [Placement.codeRegions])))
  have reader := fetchMissing (outside start.place.readerCode (by simp [Placement.codeRegions]))
    (fun _ => Snappy.GetUncompressedLength.X86_64.readerFetchedWithin
      (entry.codeValid (r := start.place.readerCode) (by simp [Placement.codeRegions])))
  have block := fetchMissing (outside start.place.blockCode (by simp [Placement.codeRegions]))
    (fun _ => blockPC (entry.codeValid (r := start.place.blockCode) (by simp [Placement.codeRegions])))
  have crc := fetchMissing (outside start.place.crcCode (by simp [Placement.codeRegions]))
    (fun _ => crcPC (entry.codeValid (r := start.place.crcCode) (by simp [Placement.codeRegions])))
  simp only [linkedFetch, wrapper, reader, block, crc, Option.map_none]

theorem Runs.deterministic {start first second : Invocation} {n m : Nat} {a b : List (List Access)}
    (entry : Entry start) (left : Runs start first n a) (right : Runs start second m b) :
    first = second ∧ n = m ∧ a = b := by
  obtain ⟨formA, countA, exitA, _, pathA⟩ := left
  obtain ⟨formB, countB, exitB, _, pathB⟩ := right
  have stopA := outsideCode entry (cpu := first.cpu) (fun r member => exitA.symm ▸ entry.returnOutside r member)
  have stopB := outsideCode entry (cpu := second.cpu) (fun r member => exitB.symm ▸ entry.returnOutside r member)
  obtain ⟨cpu, trace⟩ := pathA.unique pathB stopA stopB
  exact ⟨formA.trans ((congrArg (fun state : Cpu => { start with cpu := state }) cpu).trans formB.symm),
    countA.trans ((congrArg List.length trace).trans countB.symm), trace⟩

theorem retireWrapper {start : Invocation} {before after : Cpu} {site : Site}
    (known : siteAt site.offset = some site) (image : ImageLoaded start.place.code before.mem)
    (pc : before.rip = start.place.code + BitVec.ofNat 64 site.offset)
    (running : before.ms = none) (safe : after.ms = none) (effect : step site.instruction before = after) :
    Retires start.place.code (wrapperAccesses site before) before after := by
  have bounds := siteFits site (List.mem_of_find?_eq_some known)
  have fetched := fetched_at known image pc (by omega)
  exact ⟨⟨site.instruction, by simp only [linkedFetch, fetched], effect⟩, running, safe⟩

private theorem noWrapperAt {start : Invocation} (entry : Entry start) {region : Region} {cpu : Cpu}
    (separate : start.place.wrapperCode.disjoint region) (inside : region.contains cpu.rip 1) :
    fetch start.place.code cpu = none :=
  fetchMissing (fun overlaps => distinctAddresses separate overlaps inside)
    (fun _ => wrapperPC (entry.codeValid (r := start.place.wrapperCode) (by simp [Placement.codeRegions])))

private theorem noReaderAt {start : Invocation} (entry : Entry start) {region : Region} {cpu : Cpu}
    (separate : start.place.readerCode.disjoint region) (inside : region.contains cpu.rip 1) :
    Snappy.ReadLength.X86_64.fetch (readerBase start.place.code) cpu = none :=
  fetchMissing (fun overlaps => distinctAddresses separate overlaps inside)
    (fun _ => Snappy.GetUncompressedLength.X86_64.readerFetchedWithin
      (entry.codeValid (r := start.place.readerCode) (by simp [Placement.codeRegions])))

theorem linkReader {start : Invocation} {first final : Cpu} {trace : List (List Access)} (entry : Entry start)
    (run : Snappy.ReadLength.X86_64.Path (readerBase start.place.code) trace first final) :
    Path start.place.code trace first final := by
  have apart := (List.pairwise_cons.mp entry.disjointCode).1 start.place.readerCode (by simp)
  have valid := entry.codeValid (r := start.place.readerCode) (by simp [Placement.codeRegions])
  induction run with
  | refl => exact .done _
  | step retired _ ih =>
    obtain ⟨site, fetched, next, rfl, running, safe⟩ := retired.executed
    have within := Snappy.GetUncompressedLength.X86_64.readerFetchedWithin valid fetched
    have wrapper := noWrapperAt entry apart within
    exact .step ⟨⟨site.instruction, by simp only [linkedFetch, wrapper, fetched], next⟩, running, safe⟩ ih

theorem linkBlock {start : Invocation} {first final : Cpu} {trace : List (List Snappy.UncompressBlock.X86_64.Access)}
    (entry : Entry start) (run : Snappy.UncompressBlock.X86_64.Traced (blockBase start.place.code) trace first final) :
    Path start.place.code (trace.map (List.map blockAccess)) first final := by
  have separate := List.pairwise_cons.mp entry.disjointCode
  have wrapperApart := separate.1 start.place.blockCode (by simp)
  have readerApart := (List.pairwise_cons.mp separate.2).1 start.place.blockCode (by simp)
  have valid := entry.codeValid (r := start.place.blockCode) (by simp [Placement.codeRegions])
  induction run with
  | done => exact .done _
  | next retired _ ih =>
    obtain ⟨site, fetched, next, rfl⟩ := retired.actual
    have within := blockPC valid fetched
    have notWrapped := noWrapperAt entry wrapperApart within
    have notReader := noReaderAt entry readerApart within
    exact .step ⟨⟨site.instruction, by simp only [linkedFetch, notWrapped, notReader, fetched],
      next⟩, retired.running, retired.live⟩ ih

private theorem runningBefore {instruction : Instr} {before after : Cpu}
    (retires : step instruction before = after) (live : after.ms = none) : before.ms = none := by
  cases stopped : before.ms with
  | none => rfl
  | some why =>
    have frozen := step_stopped instruction before (by simp [Cpu.stopped, stopped])
    have impossible := congrArg Cpu.ms (frozen.symm.trans retires)
    rw [stopped, live] at impossible
    cases impossible

private theorem checksumStep {start : Invocation} {before after : Cpu} {site : Snappy.Crc32c.X86_64.Site}
    (entry : Entry start) (live : after.ms = none)
    (checked : Snappy.Crc32c.X86_64.fetchedStep (crcBase start.place.code) before = some (site, after)) :
    Retires start.place.code (checksumAccesses (Snappy.Crc32c.X86_64.observed before site)) before after := by
  unfold Snappy.Crc32c.X86_64.fetchedStep at checked
  cases found : Snappy.Crc32c.X86_64.fetch (crcBase start.place.code) before with
  | none => rw [found] at checked; cases checked
  | some instruction =>
    rw [found] at checked
    change some (instruction, step instruction.instruction before) = some (site, after) at checked
    obtain ⟨same, effect⟩ := Prod.mk.inj (Option.some.inj checked)
    subst site
    have separates := List.pairwise_cons.mp entry.disjointCode
    have later := List.pairwise_cons.mp separates.2
    have near := List.pairwise_cons.mp later.2
    have within := crcPC (entry.codeValid (r := start.place.crcCode) (by simp [Placement.codeRegions])) found
    have wrap := noWrapperAt entry (separates.1 start.place.crcCode (by simp)) within
    have reader := noReaderAt entry (later.1 start.place.crcCode (by simp)) within
    have block := fetchMissing (fun overlaps => distinctAddresses (near.1 start.place.crcCode (by simp)) overlaps within)
      (fun _ => blockPC (entry.codeValid (r := start.place.blockCode) (by simp [Placement.codeRegions])))
    exact ⟨⟨instruction.instruction, by simp only [linkedFetch, wrap, reader, block, found, Option.map_some], effect⟩,
      runningBefore effect live, live⟩

theorem linkChecksum {start : Invocation} {first final : Cpu} {trace : List Snappy.Crc32c.X86_64.Event}
    (entry : Entry start) (live : final.ms = none)
    (run : Snappy.Crc32c.X86_64.Run (crcBase start.place.code) trace first final) :
    first.ms = none ∧ Path start.place.code (trace.map checksumAccesses) first final := by
  induction run with
  | last _ fetched =>
    have step := checksumStep entry live fetched
    exact ⟨step.running, .step step (.done _)⟩
  | next _ fetched _ ih =>
    obtain ⟨midLive, tail⟩ := ih live
    have step := checksumStep entry midLive fetched
    exact ⟨step.running, .step step tail⟩

end Snappy.FrameUncompress.X86_64
