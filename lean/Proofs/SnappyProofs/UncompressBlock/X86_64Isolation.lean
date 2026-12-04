import SnappyProofs.UncompressBlock.X86_64StepMemory

namespace Snappy.UncompressBlock.X86_64

open X86

def protectedRead (initial : Cpu) (address : Val) : Prop :=
  CodeByte initial address ∨ PublicRead initial address

def agreeOn (addresses : Val → Prop) (left right : Mem) : Prop :=
  ∀ address, addresses address → left.read address = right.read address

def ProtectedEq (left right : CallState) : Prop :=
  eraseMemory left.cpu = eraseMemory right.cpu ∧ agreeOn (protectedRead left.cpu) left.cpu.mem right.cpu.mem

private theorem read_append_same {left right nextLeft nextRight : Mem} {writes : List (Val × BitVec 8)}
    (leftLog : nextLeft.bytes = writes ++ left.bytes) (rightLog : nextRight.bytes = writes ++ right.bytes)
    (address : Val) (same : left.read address = right.read address ∨ address ∈ writes.map Prod.fst) :
    nextLeft.read address = nextRight.read address := by
  unfold Mem.read at *
  rw [leftLog, rightLog, List.find?_append, List.find?_append]
  cases seen : writes.find? (fun pair => pair.1 == address)
  · rcases same with agree | new
    · exact agree
    · obtain ⟨pair, listed, found⟩ := List.mem_map.mp new
      have absent := List.find?_eq_none.mp seen pair listed
      simp [found] at absent
  · rfl

private theorem fetch_same {initial current : Cpu} {memory : Mem} {site : Site}
    (fetched : fetch initial.rip current = some site)
    (agree : agreeOn (CodeByte initial) current.mem memory) :
    fetch initial.rip { current with mem := memory } = some site := by
  let offset := (current.rip - initial.rip).toNat
  unfold fetch at fetched ⊢
  change ((siteAt offset).bind fun selected =>
    (guard (Site.bytesAt current.mem current.rip selected.bytes.length == selected.bytes) : Option Unit).bind
      fun _ => some selected) = some site at fetched
  change ((siteAt offset).bind fun selected =>
    (guard (Site.bytesAt memory current.rip selected.bytes.length == selected.bytes) : Option Unit).bind
      fun _ => some selected) = some site
  cases location : siteAt offset with
  | none =>
    rw [location] at fetched
    cases fetched
  | some selected =>
    have member := List.mem_of_find?_eq_some location
    have fits := site_within member
    have matchOffset := List.find?_some location
    have physical : selected.offset = offset := beq_iff_eq.mp matchOffset
    have address : current.rip = initial.rip + BitVec.ofNat 64 selected.offset := by
      rw [physical]
      change current.rip = initial.rip + BitVec.ofNat 64 (current.rip - initial.rip).toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm initial.rip, BitVec.sub_add_cancel]
    have same : Site.bytesAt current.mem current.rip selected.bytes.length =
        Site.bytesAt memory current.rip selected.bytes.length := by
      unfold Site.bytesAt
      apply List.map_congr_left
      intro lane listed
      have inside := List.mem_range.mp listed
      congr 1
      apply agree
      exact ⟨selected.offset + lane, by omega, by rw [address, BitVec.ofNat_add, BitVec.add_assoc]⟩
    rw [location] at fetched
    simp only [Option.bind] at fetched ⊢
    rwa [← same]

private theorem retire_with_same_reads {initial before after : Cpu} {memory : Mem} {event : List Access}
    (retired : Retired initial.rip event before after)
    (codeAgreement : agreeOn (CodeByte initial) before.mem memory)
    (readAgreement : ∀ access ∈ event, access.kind = .read → ∀ lane < access.width,
      before.mem.read (access.address + BitVec.ofNat 64 lane) =
        memory.read (access.address + BitVec.ofNat 64 lane)) :
    ∃ next writes, Retired initial.rip event {before with mem := memory} next ∧
      eraseMemory after = eraseMemory next ∧
      after.mem.bytes = writes ++ before.mem.bytes ∧ next.mem.bytes = writes ++ memory.bytes := by
  obtain ⟨first, fetched, stepEffect, trace⟩ := retired.actual
  -- The site lookup used by the traced instruction identifies the decoded bytes.
  have known : first ∈ sites := by
    let offset := (before.rip - initial.rip).toNat
    unfold fetch at fetched
    change ((siteAt offset).bind fun selected =>
      (guard (Site.bytesAt before.mem before.rip selected.bytes.length == selected.bytes) : Option Unit).bind
        fun _ => some selected) = some first at fetched
    cases atOffset : siteAt offset with
    | none =>
      rw [atOffset] at fetched
      cases fetched
    | some selected =>
      have same : selected = first := by
        rw [atOffset] at fetched
        simp [guard] at fetched
        split at fetched
        · exact Option.some.inj fetched
        · contradiction
      exact same ▸ List.mem_of_find?_eq_some atOffset
  have reads : SameReadBytes first before memory := by
    rw [trace] at readAgreement
    exact readAgreement
  obtain ⟨registers, writes, oldMemory, newMemory⟩ := step_same_reads first before memory known retired.running reads
  let next := step first.instruction {before with mem := memory}
  have newFetch := fetch_same fetched codeAgreement
  have newTrace : event = first.accesses {before with mem := memory} := trace.trans (access_mem_eq _ _ _).symm
  have nextLive : next.ms = none := by
    have equal := congrArg Cpu.ms registers
    change (step first.instruction before).ms = next.ms at equal
    rw [stepEffect] at equal
    exact equal.symm.trans retired.live
  exact ⟨next, writes, ⟨⟨first, newFetch, rfl, newTrace⟩, retired.running, nextLive⟩,
    stepEffect ▸ registers, stepEffect ▸ oldMemory, newMemory⟩

private theorem replay_related {initial current final other : Cpu} {prior : List Val} {trace : List (List Access)}
    (original : Traced initial.rip trace current final) (scope : ScopedReads initial prior trace)
    (control : eraseMemory current = eraseMemory other)
    (related : agreeOn (fun address => protectedRead initial address ∨ address ∈ prior) current.mem other.mem) :
    ∃ result, Traced initial.rip trace other result ∧ eraseMemory final = eraseMemory result ∧
      agreeOn (fun address => protectedRead initial address ∨ address ∈ prior ++ allWrites trace) final.mem result.mem := by
  induction original generalizing other prior with
  | done current =>
    exact ⟨other, .done _, control, by simpa [allWrites] using related⟩
  | @next event rest current middle final first remaining ih =>
    cases scope with
    | next reads continued =>
      have code : agreeOn (CodeByte initial) current.mem other.mem :=
        fun address owned => related address (.inl (.inl owned))
      have accessAgrees : ∀ access ∈ event, access.kind = .read → ∀ lane < access.width,
          current.mem.read (access.address + BitVec.ofNat 64 lane) =
            other.mem.read (access.address + BitVec.ofNat 64 lane) := by
        intro access present fromMemory lane inside
        exact related _ ((reads access present fromMemory lane inside).imp (fun loc => Or.inr loc.public) And.right)
      obtain ⟨next, writes, ran, nextControl, firstMem, nextMem⟩ :=
        retire_with_same_reads first code accessAgrees
      have lifted : Retired initial.rip event other next := erase_mem_eq control ▸ ran
      obtain ⟨logged, memoryEffect, loggedAddresses⟩ := first.write_history
      have sameLog : logged = writes := List.append_cancel_right (memoryEffect.symm.trans firstMem)
      subst logged
      have nextRelated : agreeOn (fun address => protectedRead initial address ∨
          address ∈ prior ++ writeAddresses event) middle.mem next.mem := by
        intro address owns
        apply read_append_same firstMem nextMem address
        rcases owns with preserved | affected
        · exact .inl (related _ (.inl preserved))
        · rcases List.mem_append.mp affected with priorWrite | newWrite
          · exact .inl (related _ (.inr priorWrite))
          · exact .inr ((loggedAddresses address).mp newWrite)
      obtain ⟨result, replay, finalControl, finalMemory⟩ := ih continued nextControl nextRelated
      exact ⟨result, .next lifted replay, finalControl, by simpa [allWrites, List.append_assoc] using finalMemory⟩

theorem isolated_trace {left right : CallState} {leftFinal rightFinal : Cpu} {leftTrace rightTrace : List (List Access)}
    (leftEntry : CallEntry left) (rightEntry : CallEntry right) (protectedInput : ProtectedEq left right)
    (leftRun : Completed left leftFinal leftTrace) (rightRun : Completed right rightFinal rightTrace) :
    leftTrace = rightTrace ∧ eraseMemory leftFinal = eraseMemory rightFinal := by
  have leftResult := completed_correct leftEntry leftRun
  have initialMem : agreeOn (fun address => protectedRead left.cpu address ∨ address ∈ []) left.cpu.mem right.cpu.mem := by
    intro address belongs
    simpa using protectedInput.2 address (by simpa using belongs)
  obtain ⟨other, replay, same, _⟩ := replay_related leftRun.1 leftResult.reads protectedInput.1 initialMem
  have sameEntry := erase_mem_eq protectedInput.1
  have sameRIP : right.cpu.rip = left.cpu.rip := by rw [sameEntry]
  have link : callerLink right.cpu = callerLink left.cpu := by
    unfold callerLink
    rw [sameEntry]
    change right.cpu.mem.readSize .q left.cpu.regs.rsp = left.cpu.mem.readSize .q left.cpu.regs.rsp
    symm
    apply Mem.readN_congr
    intro index inside
    exact protectedInput.2 _ (.inr (.inr (.inr (.inr ⟨index, inside, rfl⟩))))
  have returned : other.rip = callerLink right.cpu := by
    have pc := congrArg Cpu.rip same
    change leftFinal.rip = other.rip at pc
    exact pc.symm.trans (leftRun.2.trans link.symm)
  rw [← sameRIP] at replay
  obtain ⟨equal, equalTrace⟩ := complete_unique rightEntry replay returned rightRun.1 rightRun.2
  exact ⟨equalTrace, same.trans (congrArg eraseMemory equal)⟩

end Snappy.UncompressBlock.X86_64
