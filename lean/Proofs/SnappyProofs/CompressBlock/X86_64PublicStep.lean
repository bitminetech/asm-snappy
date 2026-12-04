import SnappyProofs.CompressBlock.X86_64PublicRelation
import SnappyProofs.CompressBlock.X86_64FetchGrant

namespace Snappy.CompressBlock.X86_64

open X86

def CurrentPublic (site : Site) (s t : Cpu) : Prop :=
  PublicRegs site.offset s t ∧ AgreeFlag (siteLive site.offset).2 s.flags t.flags

set_option maxRecDepth 32768 in
private theorem Retirement.same_lookup {base : Val} {s t : Cpu} {site : Site}
    (retired : Retirement base site s t) : siteAt (s.rip - base).toNat = some site := by
  have fetched := retired.fetched
  let offset := (s.rip - base).toNat
  change ((siteAt offset).bind fun candidate =>
    (guard (Site.bytesAt s.mem s.rip candidate.bytes.length == candidate.bytes) : Option Unit).bind
      fun _ => some candidate) = some site at fetched
  cases located : siteAt offset with
  | none => rw [located] at fetched; cases fetched
  | some candidate =>
    rw [located] at fetched
    simp [guard] at fetched
    split at fetched
    · exact fetched
    · cases fetched

theorem Retirement.same_site {base : Val} {s t nextS nextT : Cpu} {a b : Site}
    (first : Retirement base a s nextS) (second : Retirement base b t nextT)
    (pc : s.rip = t.rip) : a = b := by
  have selected := first.same_lookup
  rw [pc] at selected
  exact Option.some.inj (selected.symm.trans second.same_lookup)

theorem scalar_effect {base : Val} {s t : Cpu} {site : Site} (retired : Retirement base site s t)
    {op : ScalarOp} (encoded : op.encode = site.instruction.op)
    (valid : op.valid = true) (unlocked : op.encode.anyLocked = false) :
    observedState (definesCondition site.instruction.op) t = op.project site.instruction.len s := by
  have evaluated := ScalarOp.project_matches op site.instruction.len s valid unlocked retired.running
  rw [encoded] at evaluated
  have instruction : ({ op := site.instruction.op, len := site.instruction.len } : Instr) = site.instruction := by
    cases site.instruction
    rfl
  rw [instruction, retired.evaluated] at evaluated
  exact evaluated

private theorem fallthrough_address {base : Val} {site : Site} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) :
    s.rip + BitVec.ofNat 64 site.instruction.len = base + BitVec.ofNat 64 (site.offset + site.instruction.len) := by
  rw [pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

private theorem branch_address {base : Val} {site : Site} {s : Cpu} {disp : Val}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) :
    s.rip + BitVec.ofNat 64 site.instruction.len + disp = base + BitVec.ofNat 64 (targetOffset site disp) := by
  rw [fallthrough_address pc, BitVec.add_assoc, targetOffset, BitVec.ofNat_toNat, BitVec.setWidth_eq]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
set_option linter.unusedSimpArgs false in
theorem Retirement.successor {base : Val} {s t : Cpu} {site : Site}
    (retired : Retirement base site s t) (nonreturn : site.instruction.op ≠ .ret) :
    ∃ next ∈ successors site, t.rip = base + BitVec.ofNat 64 next := by
  obtain ⟨op, valid, unlocked, encoded⟩ := linked_scalar retired.linked
  have atSite := retired.pc_at_site
  have projected := congrArg ScalarObservation.pc (scalar_effect retired encoded valid unlocked)
  change t.rip = (op.project site.instruction.len s).pc at projected
  have staysLive := retired.succeeded
  rw [← retired.evaluated] at staysLive
  cases op with
  | jump d =>
    have instruction : site.instruction = ⟨.jmp (.rel d), site.instruction.len⟩ := by
      have operation : site.instruction.op = .jmp (.rel d) := encoded.symm
      have eta : ({ op := site.instruction.op, len := site.instruction.len } : Instr) = site.instruction := by
        cases site.instruction
        rfl
      exact eta.symm.trans (congrArg (fun op : Op => Instr.mk op site.instruction.len) operation)
    rw [instruction] at staysLive
    have canonicalTarget : canonical (s.rip + BitVec.ofNat 64 site.instruction.len + d) = true := by
      by_cases fits : canonical (s.rip + BitVec.ofNat 64 site.instruction.len + d) = true
      · exact fits
      · simp [step, Cpu.stopped, retired.running, Op.lockIllegal, Cpu.setRipChecked, fits, Cpu.halt] at staysLive
    refine ⟨targetOffset site d, by simp [successors, ← encoded, ScalarOp.encode], ?_⟩
    rw [projected, ScalarOp.project, noPublicUpdate]
    simp only [canonicalTarget, ↓reduceIte]
    exact branch_address atSite
  | branch cc d =>
    by_cases taken : cc.eval s.flags = true
    · have instruction : site.instruction = ⟨.jcc cc d, site.instruction.len⟩ := by
        have operation : site.instruction.op = .jcc cc d := encoded.symm
        have eta : ({ op := site.instruction.op, len := site.instruction.len } : Instr) = site.instruction := by
          cases site.instruction
          rfl
        exact eta.symm.trans (congrArg (fun op : Op => Instr.mk op site.instruction.len) operation)
      rw [instruction] at staysLive
      have canonicalTarget : canonical (s.rip + BitVec.ofNat 64 site.instruction.len + d) = true := by
        by_cases fits : canonical (s.rip + BitVec.ofNat 64 site.instruction.len + d) = true
        · exact fits
        · simp [step, Cpu.stopped, retired.running, Op.lockIllegal, taken, Cpu.setRipChecked, fits, Cpu.halt] at staysLive
      refine ⟨targetOffset site d, by simp [successors, ← encoded, ScalarOp.encode], ?_⟩
      rw [projected, ScalarOp.project, noPublicUpdate]
      simp only [taken, canonicalTarget, ↓reduceIte]
      exact branch_address atSite
    · refine ⟨site.offset + site.instruction.len, by simp [successors, ← encoded, ScalarOp.encode], ?_⟩
      rw [projected, ScalarOp.project, noPublicUpdate]
      simp only [taken, ite_false]
      exact fallthrough_address atSite
  | ret => exact (nonreturn encoded.symm).elim
  | shift left size dst amt =>
    refine ⟨site.offset + site.instruction.len, ?_, projected.trans (fallthrough_address atSite)⟩
    cases left <;> simp [successors, ← encoded, ScalarOp.encode]
  | _ =>
    exact ⟨site.offset + site.instruction.len, by simp [successors, ← encoded, ScalarOp.encode],
      projected.trans (fallthrough_address atSite)⟩

end Snappy.CompressBlock.X86_64
