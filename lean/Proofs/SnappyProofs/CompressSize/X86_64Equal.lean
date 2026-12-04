import SnappyProofs.CompressSize.X86_64Expected

namespace Snappy.CompressSize.X86_64

open X86
open SnappyProofs

private theorem invocationExecution (start : Invocation) (entry : InvocationEntry start) :
    runFetched start.cpu.rip 22 start.cpu = some (execute start.cpu, callTrace start.cpu) := by
  obtain ⟨trace, ran, observes⟩ := runFetched_result start.cpu entry.live entry.image
    entry.branchCanonical entry.returnCanonical
    (entry.outputAddress.symm ▸ entry.stackSeparated)
    (entry.outputAddress.symm ▸ entry.codeSeparated)
  rwa [observes] at ran

private theorem permittedImage (start : Invocation) (entry : InvocationEntry start)
    {site : Site} (member : site ∈ sites) {access : Access}
    (appears : access ∈ expectedAccesses start.cpu site) :
    permitted start.grants access := by
  have grantFetch := entry.executeImage site member
  have grantCount : rangePermitted start.grants.read (start.cpu.regs.rdi + 16#64) 8 := by
    intro i small
    have header := entry.headerExtent
    have extent := entry.accessible
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 (16 + i) = 16#64 + BitVec.ofNat 64 i from
      BitVec.ofNat_add 16 i]
    exact entry.readInput (16 + i) (by omega)
  have grantStore : rangePermitted start.grants.write start.cpu.regs.rsi 8 :=
    entry.outputAddress.symm ▸ entry.writeOutput
  simp only [expectedAccesses, List.mem_cons] at appears
  rcases appears with rfl | body
  · exact grantFetch
  · split at body
    · simp at body
      subst access
      exact grantCount
    · split at body
      · simp at body
        subst access
        exact grantStore
      · split at body
        · simp at body
          subst access
          exact entry.readStack
        · simp at body

private theorem grantedNoConflict {grants : Grants} {access other : Access}
    (within : permitted grants access) (permittedOther : permittedConcurrent grants other) :
    ¬conflicts access other := by
  rintro ⟨i, inside, j, otherInside, same, writes⟩
  have owned := within i inside
  obtain ⟨notWritten, readOnly⟩ := permittedOther j otherInside
  rw [← same] at notWritten readOnly
  cases kind : access.kind with
  | fetch =>
    have otherWrite : other.kind = .write := by simpa [kind] using writes
    exact (readOnly otherWrite).2 (by simpa [kind] using owned)
  | read =>
    have otherWrite : other.kind = .write := by simpa [kind] using writes
    exact (readOnly otherWrite).1 (by simpa [kind] using owned)
  | write =>
    exact notWritten (by simpa [kind] using owned)

private theorem referenceFor (start : Invocation) (entry : InvocationEntry start) :
    invocationReference start { start with cpu := execute start.cpu } := by
  let s := start.cpu
  have result := execute_result s entry.live entry.branchCanonical entry.returnCanonical
    (entry.outputAddress.symm ▸ entry.stackSeparated)
  have status := result.2.2.2.1
  have memory := result.2.2.2.2.1
  by_cases large : 2 ^ 32 ≤ (countWord s).toNat
  · unfold invocationReference
    dsimp only
    rw [reference_refused large]
    exact ⟨by simpa [large, SnappyReference.Refusal.status] using status,
      by simpa [large] using memory⟩
  · have fits : (countWord s).toNat < 2 ^ 32 := by omega
    let size := countWord s / 6#64 + countWord s + 56#64
    have sizeReference := reference_machine_size (countWord s) fits
    unfold invocationReference
    dsimp only
    change match SnappyReference.compressSize (countWord s).toNat with
      | .error refusal => _ | .ok n => _
    rw [sizeReference]
    have encoded : BitVec.ofNat 64 size.toNat = size := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    change (execute s).regs.rax = 0#64 ∧ (execute s).mem =
      s.mem.writeSize .q start.output (BitVec.ofNat 64 size.toNat)
    rw [encoded, ← entry.outputAddress]
    exact ⟨by simpa [large] using status, by simpa [large] using memory⟩

private theorem complete (start final : Invocation) (count : Nat) (trace : List (List Access))
    (entry : InvocationEntry start) (ran : invocationRuns start final count trace) :
    final = { start with cpu := execute start.cpu } ∧ trace = callTrace start.cpu ∧
      count = (callTrace start.cpu).length := by
  obtain ⟨number, sameContext, run⟩ := ran
  have result := Option.some.inj (run.symm.trans (invocationExecution start entry))
  have cpu : final.cpu = execute start.cpu := congrArg Prod.fst result
  have observed : trace = callTrace start.cpu := congrArg Prod.snd result
  exact ⟨by rw [sameContext, cpu], observed, number.trans (congrArg List.length observed)⟩

/-- Core equality for the x86-64 sizing body under caller-provided ownership
and code loading, using the externally reviewed artifact mapping. -/
theorem equal : Equal contract := by
  constructor
  · intro start entry
    exact ⟨{ start with cpu := execute start.cpu }, (callTrace start.cpu).length,
      callTrace start.cpu, rfl, rfl, invocationExecution start entry⟩
  · intro start final steps trace entry ran
    obtain ⟨rfl, rfl, rfl⟩ := complete start final steps trace entry ran
    have flow := execute_result start.cpu entry.live entry.branchCanonical entry.returnCanonical
      (entry.outputAddress.symm ▸ entry.stackSeparated)
    refine ⟨?_, referenceFor start entry, ⟨?_, ?_⟩, ?_, rfl, rfl, rfl, ?_⟩
    · change (callTrace start.cpu).length ≤ 22
      rw [callTrace_length]
      split <;> decide
    · intro instruction seen access appears
      obtain ⟨site, member, rfl⟩ := List.mem_map.mp seen
      exact permittedImage start entry (selectedSite_member member) appears
    · intro address outside
      have memory := flow.2.2.2.2.1
      change (execute start.cpu).mem.read address = start.cpu.mem.read address
      rw [memory]
      split
      · rfl
      · rw [entry.outputAddress]
        exact writeSize_outside _ _ _ _ outside
    · obtain ⟨live, rip, rsp, _, _, rbx, rbp, r12, r13, r14, r15, xmm⟩ := flow
      have ⟨direction, mxcsr⟩ := execute_control_state start.cpu entry.live entry.branchCanonical
      exact ⟨live, rip, rsp, rbx, rbp, r12, r13, r14, r15, xmm,
        direction.trans entry.directionClear, mxcsr⟩
    · intro instruction seen access appears other permittedOther
      obtain ⟨site, member, rfl⟩ := List.mem_map.mp seen
      exact grantedNoConflict (permittedImage start entry (selectedSite_member member) appears)
        permittedOther
  · intro left right leftFinal rightFinal leftSteps rightSteps leftTrace rightTrace hleft hright visible lrun rrun
    obtain ⟨_, rfl, rfl⟩ := complete left leftFinal leftSteps leftTrace hleft lrun
    obtain ⟨_, rfl, rfl⟩ := complete right rightFinal rightSteps rightTrace hright rrun
    obtain ⟨pc, input, output, stack, count⟩ := visible
    have same := callTrace_public pc input output stack count
    exact ⟨congrArg List.length same, same⟩
  · intro left right leftFinal rightFinal leftSteps rightSteps leftTrace rightTrace hleft hright visible lrun rrun
    obtain ⟨rfl, rfl, rfl⟩ := complete left leftFinal leftSteps leftTrace hleft lrun
    obtain ⟨rfl, rfl, rfl⟩ := complete right rightFinal rightSteps rightTrace hright rrun
    obtain ⟨⟨pc, input, output, stack, count⟩, sameReturn⟩ := visible
    have same := callTrace_public pc input output stack count
    refine ⟨congrArg List.length same, same, ?_⟩
    have outLeft := execute_result left.cpu hleft.live hleft.branchCanonical hleft.returnCanonical
      (hleft.outputAddress.symm ▸ hleft.stackSeparated)
    have outRight := execute_result right.cpu hright.live hright.branchCanonical hright.returnCanonical
      (hright.outputAddress.symm ▸ hright.stackSeparated)
    have statusLeft := outLeft.2.2.2.1
    have statusRight := outRight.2.2.2.1
    have leftMem := outLeft.2.2.2.2.1
    have rightMem := outRight.2.2.2.2.1
    rw [count] at statusLeft leftMem
    change (execute left.cpu).regs.rax = (execute right.cpu).regs.rax ∧
      (execute left.cpu).rip = (execute right.cpu).rip ∧ _
    refine ⟨statusLeft.trans statusRight.symm,
      outLeft.2.1.trans (sameReturn.trans outRight.2.1.symm), ?_⟩
    intro accepted i within
    have branch : ¬2 ^ 32 ≤ (countWord right.cpu).toNat := by
      intro large
      have refused : (execute left.cpu).regs.rax = 3#64 := by simpa [large] using statusLeft
      exact (by decide : 3#64 ≠ 0#64) (refused.symm.trans accepted)
    change (execute left.cpu).mem.read (left.output + BitVec.ofNat 64 i) =
      (execute right.cpu).mem.read (right.output + BitVec.ofNat 64 i)
    rw [leftMem, rightMem, ite_eq_right branch, ite_eq_right branch,
      hleft.outputAddress, hright.outputAddress]
    have sameOut : left.output = right.output :=
      hleft.outputAddress.symm.trans (output.trans hright.outputAddress)
    rw [sameOut]
    exact writeSize_agree _ _ _ _ within

end Snappy.CompressSize.X86_64
