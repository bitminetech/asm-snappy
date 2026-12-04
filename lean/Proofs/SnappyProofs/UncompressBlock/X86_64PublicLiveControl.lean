import SnappyProofs.UncompressBlock.X86_64PublicLivePolicy

namespace Snappy.UncompressBlock.X86_64

open X86

theorem siteOffsetOfAddress {base : Val} {s : Cpu} {site : Site}
    (known : site ∈ sites) (pc : s.rip = base + BitVec.ofNat 64 site.offset) :
    (s.rip - base).toNat = site.offset := by
  have image := site_within known
  rw [pc, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem liveFieldsAtAddress {base : Val} {offset : Nat} {address : Val}
    (inside : offset < 385) (pc : address = base + BitVec.ofNat 64 offset) :
    liveFields (address - base).toNat = liveFields offset := by
  rw [pc, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem branchRIP {state : Cpu} {target : Val} (running : state.ms = none)
    (continues : (state.setRipChecked target).ms = none) :
    (state.setRipChecked target).rip = target := by
  unfold Cpu.setRipChecked at continues ⊢
  split at continues <;> rename_i yes
  · simp [yes]
  · simp [Cpu.halt, running] at continues

set_option linter.unusedSimpArgs false in
private theorem controlPc (instruction : Instr) (state : Cpu)
    (allowed : scalarLiveSupported instruction = true)
    (live : state.ms = none) (continues : (step instruction state).ms = none) :
    let next := state.rip + BitVec.ofNat 64 instruction.len
    match instruction.op with
    | .ret => True
    | .jmp (.rel delta) => (step instruction state).rip = next + delta
    | .jcc _ delta => (step instruction state).rip = next ∨ (step instruction state).rip = next + delta
    | _ => (step instruction state).rip = next := by
  obtain ⟨op, len⟩ := instruction
  have locked : op.lockIllegal = false := liveStepUnlocked live continues
  cases op <;> try contradiction
  case jcc condition delta =>
    simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, ite_false, locked] at continues ⊢
    split at continues <;> rename_i taken
    · exact .inr (by rw [ite_eq_left taken]; exact branchRIP live continues)
    · exact .inl (by rw [ite_eq_right taken]; rfl)
  case jmp target =>
    cases target
    case rel delta =>
      simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, ite_false, locked] at continues ⊢
      exact branchRIP live continues
    case indirect => contradiction
  case ret => trivial
  case mov width dest src =>
    simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, ite_false, locked] at continues ⊢
    split <;> rename_i well
    · rw [ite_eq_left well] at continues
      simp [Cpu.halt, live] at continues
    · rfl
  case movx => simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, ite_false, locked, Cpu.setRip]
  case lea => simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, ite_false, locked, Cpu.setRip]
  case bin kind width dest src =>
    simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, ite_false, locked] at continues ⊢
    split <;> rename_i well
    · rw [ite_eq_left well] at continues
      simp [Cpu.halt, live] at continues
    · cases kind <;> first | contradiction | rfl
  case un kind width dest =>
    cases kind <;> simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, ite_false, locked, Cpu.setRip]
  case shift kind width dest amount =>
    cases amount <;>
      simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, ite_false, locked] <;>
      split <;> rfl

theorem successorAddress {base : Val} {state after : Cpu} {site : Site}
    (allowed : scalarLiveSupported site.instruction = true)
    (position : state.rip = base + BitVec.ofNat 64 site.offset)
    (live : state.ms = none) (working : after.ms = none)
    (executed : after = step site.instruction state) (notRet : site.instruction.op ≠ .ret) :
    ∃ next ∈ staticSuccessors site, after.rip = base + BitVec.ofNat 64 next := by
  have next := controlPc site.instruction state allowed live (executed ▸ working)
  rw [← executed] at next
  have moves : state.rip + BitVec.ofNat 64 site.instruction.len =
      base + BitVec.ofNat 64 (site.offset + site.instruction.len) := by
    rw [position, BitVec.ofNat_add, BitVec.add_assoc]
  unfold staticSuccessors
  cases shape : site.instruction.op <;>
    simp only [shape] at allowed next notRet ⊢
  all_goals try contradiction
  case jmp target =>
    cases target
    case rel delta =>
      rw [moves] at next
      refine ⟨relativeOffset (site.offset + site.instruction.len) delta, by simp, ?_⟩
      simpa only [relativeOffset, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc] using next
    case indirect => simp [scalarLiveSupported, shape] at allowed
  case jcc condition delta =>
    rw [moves] at next
    rcases next with jump | branch
    · exact ⟨_, by simp, jump⟩
    · refine ⟨relativeOffset (site.offset + site.instruction.len) delta, by simp, ?_⟩
      simpa only [relativeOffset, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc] using branch
  all_goals exact ⟨site.offset + site.instruction.len, by simp, next.trans moves⟩

theorem successorNeeded {site : Site} (known : site ∈ sites) {offset : Nat}
    (next : offset ∈ staticSuccessors site) :
    offset < 385 ∧ ∀ field ∈ liveFields offset, field ∈ neededAfter site := by
  have checked := List.all_eq_true.mp validLiveRows site known
  have all : (staticSuccessors site).all (fun n => (siteAt n).isSome) = true :=
    (Bool.and_eq_true_iff.mp checked).2
  have existsSite := List.all_eq_true.mp all offset next
  cases found : siteAt offset with
  | none => simp [found] at existsSite
  | some selected =>
    have belongs := List.mem_of_find?_eq_some found
    have exactOffset : selected.offset = offset := by
      unfold siteAt at found
      have matched := List.find?_some found
      change (selected.offset == offset) = true at matched
      exact beq_iff_eq.mp matched
    refine ⟨?_, fun field belongs => List.mem_flatMap.mpr ⟨offset, next, belongs⟩⟩
    have fit := site_within belongs
    have positive : 0 < selected.bytes.length := by
      have allPositive : sites.all (fun row => 0 < row.bytes.length) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp allPositive selected belongs)
    omega

end Snappy.UncompressBlock.X86_64
