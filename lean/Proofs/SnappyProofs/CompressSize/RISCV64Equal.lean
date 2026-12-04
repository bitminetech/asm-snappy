import SnappyProofs.CompressSize.RISCV64Expected

noncomputable section

namespace Snappy.CompressSize.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

private theorem siteBound {site : Site} (member : site ∈ sites) : site.offset < 61 := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem path_sites (memory : Memory) (s : CPU) {site : Site}
    (member : site ∈ linkedSites memory s) : site ∈ sites := by
  unfold linkedSites at member
  rcases List.mem_append.mp member with first | later
  · exact List.mem_of_mem_take first
  · split at later
    · exact List.mem_of_mem_drop later
    · rcases List.mem_append.mp later with before | done
      · rcases List.mem_append.mp before with arithmetic | store
        · exact List.mem_of_mem_drop (List.mem_of_mem_take arithmetic)
        · exact List.mem_of_mem_drop (List.mem_of_mem_take store)
      · exact List.mem_of_mem_drop (List.mem_of_mem_take done)

private theorem find_site {site : Site} (member : site ∈ sites) :
    sites.find? (fun other => other.offset == site.offset) = some site := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem trace_map (s : CPU) (path : List Site)
    (owned : ∀ site ∈ path, site ∈ sites) :
    observationTrace s (path.map (describe s.pc)) = path.flatMap (siteTrace s) := by
  induction path with
  | nil => rfl
  | cons site rest ih =>
    have member := owned site List.mem_cons_self
    have offset : ((describe s.pc site).1 - s.pc).toNat = site.offset := by
      unfold describe
      change (s.pc + BitVec.ofNat 64 site.offset - s.pc).toNat = _
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      have inside := siteBound member
      exact Nat.mod_eq_of_lt (by omega)
    simp only [List.map_cons, observationTrace, List.flatMap_cons, offset, find_site member]
    exact congrArg (siteTrace s site ++ ·) (ih (fun row inRest => owned row (List.mem_cons_of_mem _ inRest)))

private theorem as_path {base : Addr} {start final : RegisterMachine} {path : List Site}
    (run : FetchedRun base start path final) : FetchedPath (describe base) start path final := by
  induction path generalizing start with
  | nil => exact run
  | cons site rest ih =>
    obtain ⟨after, pc, retired, tail⟩ := run
    exact ⟨after, pc, retired, ih tail⟩

private theorem canonical_run (start : Invocation) (entry : InvocationEntry start) :
    ∃ final, CompletedPath (start.cpu.reg 1) start.machine
        ((linkedSites start.memory start.cpu).map (describe start.cpu.pc)) final ∧
      ReferenceResult start.machine start.cpu start.memory final ∧
      final.regs.get? .PC = some (start.cpu.reg 1) ∧ PreservedRegisters start.cpu final ∧
      MemoryFootprint start.machine final (outputAddress start.cpu) ∧
      SystemRegistersAgree start.machine final := by
  obtain ⟨final, run, reference, returnPC, abi, frame, effects⟩ :=
    run_fetched_call start.machine start.cpu start.memory entry.toSizingEntry
  have noEarly : ∀ site ∈ linkedSites start.memory start.cpu,
      (describe start.cpu.pc site).1 ≠ start.cpu.reg 1 := by
    intro site member same
    have inside := siteBound (path_sites _ _ member)
    exact entry.returnOutside ⟨site.offset, by omega, same.symm⟩
  exact ⟨final, FetchedPath.to_completed _ (as_path run) noEarly returnPC,
    reference, returnPC, abi, frame, effects⟩

private theorem canonical_trace (start : Invocation) :
    observationTrace start.cpu ((linkedSites start.memory start.cpu).map (describe start.cpu.pc)) =
      (linkedSites start.memory start.cpu).flatMap (siteTrace start.cpu) :=
  trace_map _ _ (fun _ member => path_sites _ _ member)

private theorem fetch_within {base : Addr} {site : Site} (member : site ∈ sites)
    {granule : Addr × Nat}
    (chosen : granule ∈ fetchGranules (base + BitVec.ofNat 64 site.offset) site.encoding) :
    ∀ i < granule.2, ImageByte base (granule.1 + BitVec.ofNat 64 i) := by
  let pc := base + BitVec.ofNat 64 site.offset
  have bound := siteBound member
  have low (i : Nat) (inside : i < 4) : ImageByte base (pc + BitVec.ofNat 64 i) := by
    refine ⟨site.offset + i, by omega, ?_⟩
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have high (i : Nat) (inside : i < 2) :
      ImageByte base (pc + 2#64 + BitVec.ofNat 64 i) := by
    have byte := low (2 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at byte
    exact byte
  change granule ∈ fetchGranules pc site.encoding at chosen
  unfold fetchGranules at chosen
  split at chosen
  · have same : granule = (pc, 4) := by simpa using chosen
    subst granule
    exact low
  · cases bits : site.encoding with
    | compressed word =>
      have same : granule = (pc, 2) := by simpa [bits] using chosen
      subst granule
      exact fun i small => low i (by omega)
    | base word =>
      have which : granule = (pc, 2) ∨ granule = (pc + 2#64, 2) := by
        simpa [bits] using chosen
      rcases which with rfl | rfl
      · exact fun i small => low i (by omega)
      · exact high

private theorem site_granted (start : Invocation) (entry : InvocationEntry start)
    {site : Site} (member : site ∈ sites) {access : Access} (emitted : access ∈ siteTrace start.cpu site) :
    WithinGrants start access := by
  unfold siteTrace at emitted
  rcases List.mem_append.mp emitted with fetch | data
  · obtain ⟨granule, atGranule, rfl⟩ := List.mem_map.mp fetch
    exact fetch_within member atGranule
  · split at data
    · have exactly : access = ⟨.read, countAddress start.cpu, 8⟩ := by simpa using data
      subst access
      intro i small
      have header := entry.headerExtent
      have extent := entry.headerAccessible
      change i < 8 at small
      refine ⟨16 + i, by omega, ?_⟩
      change start.cpu.reg 10 + (16 : Addr) + BitVec.ofNat 64 i = _
      have literal : (16 : Addr) = 16#64 := rfl
      rw [literal, BitVec.ofNat_add, BitVec.add_assoc]
    · split at data
      · have exactly : access = ⟨.write, outputAddress start.cpu, 8⟩ := by simpa using data
        subst access
        exact fun i small => ⟨i, small, rfl⟩
      · simp at data

private theorem trace_granted (start : Invocation) (entry : InvocationEntry start)
    (access : Access)
    (emitted : access ∈ (linkedSites start.memory start.cpu).flatMap (siteTrace start.cpu)) :
    WithinGrants start access := by
  obtain ⟨site, present, atSite⟩ := List.mem_flatMap.mp emitted
  exact site_granted start entry (path_sites _ _ present) atSite

private theorem no_conflict {start : Invocation} {core other : Access}
    (granted : WithinGrants start core) (allowed : PermittedConcurrentAccess start other) :
    ¬Conflicts core other := by
  rintro ⟨i, inside, j, remote, same, writes⟩
  have owned := granted i inside
  obtain ⟨noOutput, readonly⟩ := allowed j remote
  rw [← same] at noOutput readonly
  cases kind : core.kind with
  | fetch =>
    have otherWrites : other.kind = .write := by simpa [kind] using writes
    exact (readonly otherWrites).2 (by simpa [kind] using owned)
  | read =>
    have otherWrites : other.kind = .write := by simpa [kind] using writes
    exact (readonly otherWrites).1 (by simpa [kind] using owned)
  | write => exact noOutput (by simpa [kind] using owned)

private theorem entry_terminates (start : Invocation) (entry : InvocationEntry start) :
    ∃ final steps trace, CompletedRun start final steps trace := by
  obtain ⟨machine, run, _⟩ := canonical_run start entry
  let observed := (linkedSites start.memory start.cpu).map (describe start.cpu.pc)
  exact ⟨start.withMachine machine, observed.length, observationTrace start.cpu observed,
    observed, run, rfl, rfl, rfl⟩

private theorem complete_correct {start final : Invocation} {steps : Nat} {trace : List Access}
    (entry : InvocationEntry start) (run : CompletedRun start final steps trace) :
    steps ≤ 20 ∧ ReferencePostcondition start final ∧ FramePostcondition start final trace ∧
      ABIPostcondition start final ∧ EffectsPostcondition start final := by
  obtain ⟨machine, primary, reference, pc, abi, footprint, system⟩ := canonical_run start entry
  obtain ⟨observed, completed, _, count, seen⟩ := run
  obtain ⟨observations, finalMachine⟩ := primary.deterministic completed
  have size : steps = (linkedSites start.memory start.cpu).length := by
    rw [count, ← observations, List.length_map]
  have access : trace = (linkedSites start.memory start.cpu).flatMap (siteTrace start.cpu) := by
    rw [seen, ← observations, canonical_trace]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [size]
    exact linkedSites_bound _ _
  · unfold ReferencePostcondition
    rw [← finalMachine]
    exact reference
  · rw [← finalMachine]
    exact footprint
  · intro operation member
    rw [access] at member
    exact trace_granted start entry operation member
  · rw [← finalMachine]
    exact pc
  · rw [← finalMachine]
    exact abi
  · rw [← finalMachine]
    exact system
  · intro a used b allowed
    exact no_conflict (trace_granted start entry a used) allowed

private theorem complete_shape {start final : Invocation} {steps : Nat} {trace : List Access}
    (entry : InvocationEntry start) (run : CompletedRun start final steps trace) :
    steps = (linkedSites start.memory start.cpu).length ∧
      trace = (linkedSites start.memory start.cpu).flatMap (siteTrace start.cpu) := by
  obtain ⟨_, primary, _⟩ := canonical_run start entry
  obtain ⟨_, complete, _, count, seen⟩ := run
  obtain ⟨observations, _⟩ := primary.deterministic complete
  refine ⟨?_, ?_⟩
  · rw [count, ← observations, List.length_map]
  · rw [seen, ← observations, canonical_trace]

private theorem trace_public {left right : Invocation} (same : PublicEq left right) :
    (linkedSites left.memory left.cpu).flatMap (siteTrace left.cpu) =
      (linkedSites right.memory right.cpu).flatMap (siteTrace right.cpu) := by
  obtain ⟨pc, input, output, count⟩ := same
  have sameSite : siteTrace left.cpu = siteTrace right.cpu := by
    funext site
    simp only [siteTrace, describe, pc, countAddress, input, output]
  simp only [linkedSites, count, sameSite]

private theorem complete_public {left right leftFinal rightFinal : Invocation}
    {leftSteps rightSteps : Nat} {leftTrace rightTrace : List Access}
    (leftEntry : InvocationEntry left) (rightEntry : InvocationEntry right)
    (same : PublicEq left right)
    (leftRun : CompletedRun left leftFinal leftSteps leftTrace)
    (rightRun : CompletedRun right rightFinal rightSteps rightTrace) :
    leftSteps = rightSteps ∧ leftTrace = rightTrace := by
  obtain ⟨leftLength, leftShape⟩ := complete_shape leftEntry leftRun
  obtain ⟨rightLength, rightShape⟩ := complete_shape rightEntry rightRun
  refine ⟨?_, leftShape.trans ((trace_public same).trans rightShape.symm)⟩
  rw [leftLength, rightLength]
  simp only [linkedSites, same.2.2.2]

private theorem complete_isolated {left right leftFinal rightFinal : Invocation}
    {leftSteps rightSteps : Nat} {leftTrace rightTrace : List Access}
    (leftEntry : InvocationEntry left) (rightEntry : InvocationEntry right)
    (same : ProtectedEq left right) (leftRun : CompletedRun left leftFinal leftSteps leftTrace)
    (rightRun : CompletedRun right rightFinal rightSteps rightTrace) :
    leftSteps = rightSteps ∧ leftTrace = rightTrace ∧ OutcomeEq leftFinal rightFinal := by
  obtain ⟨length, trace⟩ := complete_public leftEntry rightEntry same.publicView leftRun rightRun
  obtain ⟨_, leftRef, _, leftABI, _⟩ := complete_correct leftEntry leftRun
  obtain ⟨_, rightRef, _, rightABI, _⟩ := complete_correct rightEntry rightRun
  obtain ⟨_, _, leftMeta, _, _⟩ := leftRun
  obtain ⟨_, _, rightMeta, _, _⟩ := rightRun
  have leftOutput : outputAddress leftFinal.cpu = outputAddress left.cpu := by
    rw [leftMeta]
    rfl
  have rightOutput : outputAddress rightFinal.cpu = outputAddress right.cpu := by
    rw [rightMeta]
    rfl
  have position := same.publicView.2.2.1
  have count := same.publicView.2.2.2
  unfold ReferencePostcondition ReferenceResult at leftRef rightRef
  rw [← count] at rightRef
  refine ⟨length, trace, ?_, leftABI.1.trans ((congrArg some same.link).trans rightABI.1.symm), ?_⟩
  · cases result : SnappyReference.compressSize (countWord left.memory left.cpu).toNat <;>
      rw [result] at leftRef rightRef <;> exact leftRef.1.trans rightRef.1.symm
  · intro succeeds i inside
    rw [leftOutput, rightOutput]
    cases result : SnappyReference.compressSize (countWord left.memory left.cpu).toNat with
    | error refusal =>
      rw [result] at leftRef
      rw [leftRef.1] at succeeds
      have nonzero : BitVec.ofNat 64 refusal.status ≠ (0 : Addr) := by
        cases refusal <;> decide +kernel
      exact False.elim (nonzero (Option.some.inj succeeds))
    | ok size =>
      rw [result] at leftRef rightRef
      rw [leftRef.2, rightRef.2, ← position]
      apply putByteList_agrees_at_store
      refine ⟨(BitVec.ofNat 64 size).extractLsb' (8 * i) 8, ?_⟩
      rw [storeBytes, List.mem_ofFn]
      exact ⟨⟨i, inside⟩, rfl⟩

end Snappy.CompressSize.RISCV64

namespace RISCV64.snappy_compress_size

open Snappy.CompressSize.RISCV64

theorem equal : SnappyProofs.Equal expected where
  terminates := entry_terminates
  correct := complete_correct
  publicTrace := complete_public
  isolated := complete_isolated

end RISCV64.snappy_compress_size
