import SnappyProofs.CompressBlock.X86_64ReadScope

namespace Snappy.CompressBlock.X86_64

open X86

set_option maxRecDepth 32768

private theorem live_requirements {site : Site} (known : site ∈ sites) :
    (neededRegs site.instruction.op).all (offsetUses site.offset) = true ∧
    ((requiredCondition site.instruction.op).1 = true → (siteLive site.offset).2.1 = true) ∧
    ((requiredCondition site.instruction.op).2 = true → (siteLive site.offset).2.2 = true) := by
  have validating := List.all_eq_true.mp linked_live_dependencies site known
  unfold localLivenessOK at validating
  obtain ⟨requirements, _⟩ := Bool.and_eq_true_iff.mp validating
  obtain ⟨requirements, last⟩ := Bool.and_eq_true_iff.mp requirements
  obtain ⟨registers, first⟩ := Bool.and_eq_true_iff.mp requirements
  refine ⟨registers, ?_, ?_⟩
  · intro need
    rw [need] at first
    exact first
  · intro need
    rw [need] at last
    exact last

private theorem live_successor {site : Site} (known : site ∈ sites) {next : Nat}
    (edge : next ∈ successors site) :
    (∀ r, offsetUses next r = true → r ∉ replacedReg site.instruction.op → offsetUses site.offset r = true) ∧
    ((siteLive next).2.1 = true ∨ (siteLive next).2.2 = true → definesCondition site.instruction.op = true) ∧
    (∀ reg size, site.instruction.op = .pop size (.reg reg) → offsetUses next reg = false) := by
  have validating := List.all_eq_true.mp linked_live_dependencies site known
  unfold localLivenessOK at validating
  have edges := (Bool.and_eq_true_iff.mp validating).2
  have follow := List.all_eq_true.mp edges next edge
  obtain ⟨first, pop⟩ := Bool.and_eq_true_iff.mp follow
  obtain ⟨registers, flags⟩ := Bool.and_eq_true_iff.mp first
  refine ⟨?_, ?_, ?_⟩
  · intro r necessary unmodified
    have haveRegister := List.all_eq_true.mp registers r (by cases r <;> simp [GPR.all])
    rw [necessary] at haveRegister
    have noHit : (replacedReg site.instruction.op).contains r = false := by
      cases found : (replacedReg site.instruction.op).contains r with
      | false => rfl
      | true =>
        obtain ⟨other, belongs, checked⟩ := List.contains_iff_exists_mem_beq.mp found
        have equality : other = r := by cases other <;> cases r <;> try cases checked <;> rfl
        exact (unmodified (equality ▸ belongs)).elim
    rw [noHit] at haveRegister
    exact haveRegister
  · intro carries
    rcases carries with left | right
    · rw [left] at flags
      simpa using flags
    · rw [right] at flags
      simpa using flags
  · intro reg size atPop
    rw [atPop] at pop
    exact by simpa using pop

theorem Retirement.next_offset {base : Val} {s u v : Cpu} {current following : Site}
    (retired : Retirement base current s u) (continued : Retirement base following u v)
    (nonreturn : current.instruction.op ≠ .ret) : following.offset ∈ successors current := by
  obtain ⟨next, choice, nextPC⟩ := retired.successor nonreturn
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp (nextPC.symm.trans continued.pc_at_site))
  have linked : ∃ neighbor, siteAt next = some neighbor := successor_linked retired.linked choice
  obtain ⟨neighbor, fetched⟩ := linked
  have marked := List.find?_some (p := fun candidate : Site => candidate.offset == next) (l := sites) (a := neighbor) fetched
  have offset : neighbor.offset = next := beq_iff_eq.mp marked
  have bound : next < 2 ^ 64 := by
    have fits := siteBound (List.mem_of_find?_eq_some fetched)
    omega
  have followingBound : following.offset < 2 ^ 64 := by have fits := siteBound continued.linked; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt followingBound] at same
  exact same ▸ choice

structure PublicStepResult (known : Val → Prop) (site : Site) (s t s' t' : Cpu) : Prop where
  observations : site.observation s s' = site.observation t t'
  pc : s'.rip = t'.rip
  agreement : AgreeCells (AvailableAfter known site s) s'.mem t'.mem

private theorem Retirement.paired_projection {base : Val} {known : Val → Prop} {site : Site} {s t s' t' : Cpu}
    (left : Retirement base site s s') (right : Retirement base site t t')
    (pc : s.rip = t.rip) (assumed : CurrentPublic site s t)
    (available : AgreeCells known s.mem t.mem) (readable : ReadablePublic known site s)
    (privateSafe : KeepsPrivate known site s)
    {keep : GPR → Prop} (registers : ∀ r, keep r → r ∉ replacedReg site.instruction.op → s.regs.get r = t.regs.get r)
    (unobserved : ∀ size dst, site.instruction.op = .pop size (.reg dst) → ¬keep dst) :
    AgreedProjection keep known (publicStore site s)
      (observedState (definesCondition site.instruction.op) s') (observedState (definesCondition site.instruction.op) t') := by
  obtain ⟨op, enabled, unlocked, encoded⟩ := linked_scalar left.linked
  have demands := live_requirements left.linked
  have arguments : AgreeRegs (neededRegs op.encode) s t := by
    rw [encoded]
    exact fun reg member => assumed.1 reg (List.all_eq_true.mp demands.1 reg member)
  have conditions : AgreeFlag (requiredCondition op.encode) s.flags t.flags := by
    rw [encoded]
    exact ⟨fun required => assumed.2.1 (demands.2.1 required), fun required => assumed.2.2 (demands.2.2 required)⟩
  have before : op.readsPublic → EqualReadWords site s t :=
    fun enabled => scope_to_words available readable ((readsPrivate_of_encoded encoded.symm).mpr enabled)
  have restoreUnused (reg : GPR) (privateReg : PrivateRestore op reg) : ¬keep reg := by
    cases op <;> try cases privateReg
    exact unobserved .q _ encoded.symm
  have privateSafe' (addr : Val) (permitted : known addr) : ¬PrivateSaveSlot op s addr :=
    fun hit => privateSafe addr permitted ((privateStore_of_encoded encoded.symm).mpr hit)
  have pair := ScalarOp.project_public encoded.symm enabled pc arguments conditions
    (by rwa [encoded]) restoreUnused before available privateSafe'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg ScalarObservation.pc (scalar_effect left encoded enabled unlocked)).trans
      (pair.pc.trans (congrArg ScalarObservation.pc (scalar_effect right encoded enabled unlocked)).symm)
  · rw [scalar_effect left encoded enabled unlocked, scalar_effect right encoded enabled unlocked]
    exact pair.registers
  · rw [scalar_effect left encoded enabled unlocked, scalar_effect right encoded enabled unlocked]
    exact pair.memory
  · rw [scalar_effect left encoded enabled unlocked, scalar_effect right encoded enabled unlocked]
    exact pair.flags
  · rw [scalar_effect left encoded enabled unlocked, scalar_effect right encoded enabled unlocked]
    exact fun address written => pair.newMemory _ ((publicStore_of_encoded encoded.symm).mp written)

private theorem Retirement.step_events {base : Val} {known : Val → Prop} {site : Site} {s t s' t' : Cpu}
    (retired : Retirement base site s s') (pc : s.rip = t.rip) (registers : PublicRegs site.offset s t)
    {keep : GPR → Prop} (paired : AgreedProjection keep known (publicStore site s)
      (observedState (definesCondition site.instruction.op) s') (observedState (definesCondition site.instruction.op) t')) :
    PublicStepResult known site s t s' t' := by
  have nextPC : s'.rip = t'.rip := paired.pc
  refine ⟨?_, nextPC, fun addr knownAddr => knownAddr.elim (paired.memory addr) (paired.newMemory addr)⟩
  simp only [Site.observation, pc, nextPC, site.dataIndependent retired.linked pc registers]

theorem Retirement.paired_next {base : Val} {known : Val → Prop} {site following : Site} {s t s' t' : Cpu}
    (left : Retirement base site s s') (right : Retirement base site t t')
    (pc : s.rip = t.rip) (before : CurrentPublic site s t)
    (available : AgreeCells known s.mem t.mem) (readable : ReadablePublic known site s)
    (privateSafe : KeepsPrivate known site s) (next : following.offset ∈ successors site) :
    PublicStepResult known site s t s' t' ∧ CurrentPublic following s' t' := by
  have outgoing := live_successor left.linked next
  let keep := fun r => offsetUses following.offset r = true
  have pair := left.paired_projection right pc before available readable privateSafe
    (keep := keep) (fun reg necessary notModified => before.1 reg (outgoing.1 reg necessary notModified))
    (fun size dst op kept => by
      change offsetUses following.offset dst = true at kept
      rw [outgoing.2.2 dst size op] at kept
      cases kept)
  refine ⟨left.step_events pc before.1 pair, pair.registers, ?_⟩
  constructor
  · intro need
    have exactFlags := pair.flags
    rw [observedState, observedState, outgoing.2.1 (.inl need)] at exactFlags
    exact congrArg Prod.fst (Option.some.inj exactFlags)
  · intro need
    have exactFlags := pair.flags
    rw [observedState, observedState, outgoing.2.1 (.inr need)] at exactFlags
    exact congrArg Prod.snd (Option.some.inj exactFlags)

theorem Retirement.paired_return {base : Val} {known : Val → Prop} {site : Site} {s t s' t' : Cpu}
    (left : Retirement base site s s') (right : Retirement base site t t')
    (pc : s.rip = t.rip) (before : CurrentPublic site s t)
    (available : AgreeCells known s.mem t.mem) (readable : ReadablePublic known site s)
    (privateSafe : KeepsPrivate known site s) (returns : site.instruction.op = .ret) :
    PublicStepResult known site s t s' t' ∧ s'.regs.rax = t'.regs.rax := by
  have needRax := List.all_eq_true.mp (live_requirements left.linked).1 .rax (by simp [returns, neededRegs])
  have sameRax := before.1 .rax needRax
  have pair := left.paired_projection right pc before available readable privateSafe
    (keep := (· = .rax)) (fun _ same _ => same ▸ sameRax)
      (fun size dst selected => by rw [returns] at selected; cases selected)
  exact ⟨left.step_events pc before.1 pair, pair.registers .rax rfl⟩

end Snappy.CompressBlock.X86_64
