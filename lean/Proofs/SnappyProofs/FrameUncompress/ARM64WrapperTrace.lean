import SnappyProofs.FrameUncompress.ARM64Expected

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

theorem mappedCodeByte {s : Invocation} (entry : Entry s)
    {region : Region} (belongs : region ∈ codeRegions s) {i : Nat} (fits : i < region.size) :
    CodePC s (region.base + BitVec.ofNat 64 i) :=
  ⟨region, belongs, containsOffset (entry.valid region (List.mem_append_left _ (List.mem_append_left _ belongs)))
    (by omega) (by decide)⟩

private theorem wrapperCodeByte {s : Invocation} (entry : Entry s) (site : Site) :
    CodePC s (address s.code site) := by
  change CodePC s ((wrapperRegion s).base + BitVec.ofNat 64 (4 * site.val))
  apply mappedCodeByte entry (region := wrapperRegion s) (by simp [codeRegions])
  have size := site.isLt
  change site.val < 144 at size
  change 4 * site.val < 576
  omega

theorem stepFetched {base : Addr} {s t : State} {instruction : Instr}
    (actual : Step (program base) s t) (fetched : (program base).fetchMem s.mem s.pc = some instruction) :
    s.status = .Running ∧ t = (program base).evalInst instruction s := by
  cases actual with
  | exec running selected =>
    exact ⟨running, congrArg (fun op => (program base).evalInst op s) (Option.some.inj (selected.symm.trans fetched))⟩
  | halt_unmapped _ missing _ => rw [fetched] at missing; contradiction
  | extern _ hook _ _ => cases hook
  | extern_fault _ hook _ => cases hook

def rowAccess (base : Addr) (row : Row) : List Access :=
  ((decoded row.1).map (observeAccess base row.2)).getD []

theorem wrapperPath {s : Invocation} (entry : Entry s) {rows : List Row} {first finish : State}
    (steps : WrapperSteps s.code rows first finish) :
    ActualPath s rows.length (rows.flatMap (rowAccess s.code)) first finish := by
  induction steps with
  | done _ => exact .stop _
  | @step remaining before mid final site pc loaded actual _ tail =>
    have decodes := all_decode site
    cases opcode : decoded site with
    | none => simp [opcode] at decodes
    | some instruction =>
      have fetched : (program s.code).fetchMem before.mem before.pc = some instruction := by
        rw [pc, fetch loaded site, opcode]
      have ⟨running, effect⟩ := stepFetched actual fetched
      have region : CodePC s before.pc := pc.symm ▸ wrapperCodeByte entry site
      have tail' : ActualPath s remaining.length (remaining.flatMap (rowAccess s.code))
          ((program s.code).evalInst instruction before) final := effect ▸ tail
      simpa only [List.length_cons, List.flatMap_cons, rowAccess, opcode, Option.map_some, Option.getD_some] using
        ActualPath.step region running fetched tail'

private theorem capacityOwned (s : Invocation) {a : Addr} (inside : CapacityByte s a) :
    MutableByte s a := by
  have h : s.output.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ s.output.toNat + 8 := inside
  refine ⟨outputRegion s, by simp [mutableRegions], ?_⟩
  change s.output.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ s.output.toNat + max 8 s.capacity
  exact ⟨h.1, by have := h.2; omega⟩

theorem ownedPreventsConflict {s : Invocation} {earlier : List Access} {event foreign : Access}
    (own : OwnsEvent s earlier event) (share : PermittedForeign s foreign) : ¬Conflicts event foreign := by
  rintro ⟨ptr, touched, other, exclusive⟩
  have theirs := share ptr other
  have ours := own ptr touched
  cases kind : event.kind
  · rcases exclusive with impossible | write
    · simp [kind] at impossible
    · rw [kind] at ours
      exact theirs.2 write (.inr ours)
  · rcases exclusive with impossible | write
    · simp [kind] at impossible
    · rw [kind] at ours
      rcases ours with borrowed | frame | cap | ⟨output, _⟩
      · exact theirs.2 write (.inl borrowed)
      · exact theirs.1 ⟨frameRegion s, by simp [mutableRegions], frame⟩
      · exact theirs.1 (capacityOwned s cap)
      · exact theirs.1 ⟨outputRegion s, by simp [mutableRegions], output⟩
  · rw [kind] at ours
    exact theirs.1 ours

end Snappy.FrameUncompress.ARM64
