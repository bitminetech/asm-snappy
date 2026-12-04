import SnappyProofs.UncompressBlock.X86_64AccessPolicy
import SnappyProofs.UncompressBlock.X86_64Memory

namespace Snappy.UncompressBlock.X86_64

open X86

private def storeEffect (instruction : Instr) (before : Cpu) : Mem :=
  match instruction.op with
  | .mov width (.mem address) source =>
    let next := before.rip + BitVec.ofNat 64 instruction.len
    before.mem.writeSize width (address.addr before next) (before.readOperand width next source)
  | _ => before.mem

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 6000000 in
private theorem step_memory (instruction : Instr) (before : Cpu) (admittedInstruction : admitted instruction = true)
    (running : before.ms = none) (live : (step instruction before).ms = none) :
    (step instruction before).mem = storeEffect instruction before := by
  obtain ⟨op, len⟩ := instruction
  cases op <;> try exact False.elim (Bool.noConfusion admittedInstruction)
  case' mov width target src =>
    cases target
    case' reg register high =>
      cases high <;> cases register <;> try exact False.elim (Bool.noConfusion admittedInstruction)
    case imm =>
      exact False.elim (Bool.noConfusion admittedInstruction)
    case mem address =>
      simp only [step, storeEffect, Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, ite_false] at live ⊢
      by_cases illegal : (Op.mov width (.mem address) src).lockIllegal = true
      · rw [ite_eq_left illegal] at live
        simp [Cpu.halt, running] at live
      · rw [ite_eq_right illegal] at live ⊢
        by_cases malformed : (!wellFormed2 (.mem address) src) = true
        · rw [ite_eq_left malformed] at live
          simp [Cpu.halt, running] at live
        · rw [ite_eq_right malformed]
          rfl
  case' bin kind width target src =>
    cases target <;> try exact False.elim (Bool.noConfusion admittedInstruction)
    case' reg register high =>
      cases high <;> cases register <;> try exact False.elim (Bool.noConfusion admittedInstruction)
      all_goals cases kind
  case' un kind width target =>
    cases target <;> try exact False.elim (Bool.noConfusion admittedInstruction)
    case' reg register high =>
      cases high <;> cases register <;> try exact False.elim (Bool.noConfusion admittedInstruction)
      all_goals cases kind
  case' shift kind width target amount =>
    cases target <;> try exact False.elim (Bool.noConfusion admittedInstruction)
    case' reg register high =>
      cases high <;> cases register <;> try exact False.elim (Bool.noConfusion admittedInstruction)
  case' jmp target =>
    cases target <;> try exact False.elim (Bool.noConfusion admittedInstruction)
  all_goals
    simp only [step, storeEffect, Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, ite_false] at live ⊢
    repeat' first
    | solve | rfl
    | split
    | simp only [Cpu.halt, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.writeOperand, Cpu.writeMem,
        Cpu.setRipChecked, Cpu.undefBit, Regs.set]

private theorem site_writes (site : Site) (state : Cpu) :
    ∃ appended : List (Val × BitVec 8),
      (storeEffect site.instruction state).bytes = appended ++ state.mem.bytes ∧
      ∀ address, address ∈ writeAddresses (site.accesses state) ↔ address ∈ appended.map Prod.fst := by
  obtain ⟨offset, bytes, instruction⟩ := site
  obtain ⟨op, len⟩ := instruction
  cases op
  case' movx kind dstWidth srcWidth dst src =>
    cases src <;>
      exact ⟨[], rfl, by simp [writeAddresses, Access.writeAddresses, Site.accesses]⟩
  all_goals
    try (solve | refine ⟨[], rfl, ?_⟩; simp [writeAddresses, Access.writeAddresses, Site.accesses])
  case mov width dst src =>
    cases dst
    case reg register high =>
      cases src <;>
        exact ⟨[], rfl, by simp [writeAddresses, Access.writeAddresses, Site.accesses]⟩
    case imm immediate =>
      cases src <;>
        exact ⟨[], rfl, by simp [writeAddresses, Access.writeAddresses, Site.accesses]⟩
    case mem destination =>
      let next := state.rip + BitVec.ofNat 64 len
      let address := destination.addr state next
      let value := state.readOperand width next src
      obtain ⟨updates, bytesEq, belongs⟩ := writeN_written state.mem address value width.bytes
      refine ⟨updates, bytesEq, ?_⟩
      intro target
      rw [← belongs]
      simp [writeAddresses, Access.writeAddresses, Site.accesses, Region, address, next,
        List.mem_map, List.mem_range, eq_comm, and_comm]

theorem Retired.write_history {base : Val} {entry exit : Cpu} {event : List Access}
    (retired : Retired base event entry exit) :
    ∃ updates : List (Val × BitVec 8), exit.mem.bytes = updates ++ entry.mem.bytes ∧
      ∀ address, address ∈ writeAddresses event ↔ address ∈ updates.map Prod.fst := by
  obtain ⟨site, member, _, actual, effect⟩ := retired.selected
  have live : (step site.instruction entry).ms = none := effect ▸ retired.live
  have mem := step_memory site.instruction entry (List.all_eq_true.mp image_admitted site member) retired.running live
  rw [actual, effect, mem]
  exact site_writes site entry

theorem Traced.write_history {base : Val} {entry exit : Cpu} {trace : List (List Access)}
    (replay : Traced base trace entry exit) :
    ∃ updates : List (Val × BitVec 8), exit.mem.bytes = updates ++ entry.mem.bytes ∧
      ∀ address, address ∈ allWrites trace ↔ address ∈ updates.map Prod.fst := by
  induction replay with
  | done =>
    exact ⟨[], rfl, by simp [allWrites]⟩
  | next first _ ih =>
    obtain ⟨initial, initialHistory, firstWrites⟩ := first.write_history
    obtain ⟨later, suffix, restWrites⟩ := ih
    refine ⟨later ++ initial, by rw [suffix, initialHistory, List.append_assoc], ?_⟩
    intro address
    simp only [allWrites, List.flatMap_cons, List.mem_append, List.map_append] at *
    rw [firstWrites, restWrites]
    exact or_comm


theorem writesSince_superset {initial current final : Cpu} {base : Val} {trace : List (List Access)}
    (outside : CellsUnchangedOutsideOutput initial current)
    (replay : Traced base trace current final) :
    ∀ address ∈ writesSince initial final, address ∈ writesSince initial current ++ allWrites trace := by
  obtain ⟨existing, mem, _⟩ := outside
  obtain ⟨new, finalBytes, complete⟩ := replay.write_history
  have updated : final.mem.bytes = (new ++ existing) ++ initial.mem.bytes := by
    rw [finalBytes, mem, List.append_assoc]
  rw [writesSince_eq updated, writesSince_eq mem, List.map_append]
  intro address belongs
  rcases List.mem_append.mp belongs with new | old
  · exact List.mem_append_right _ ((complete address).mpr new)
  · exact List.mem_append_left _ old

theorem scopes_append {initial current middle : Cpu} {base : Val} {left right : List (List Access)}
    (outside : CellsUnchangedOutsideOutput initial current) (first : Traced base left current middle)
    (leftScope : ScopedReads initial (writesSince initial current) left)
    (rightScope : ScopedReads initial (writesSince initial middle) right) :
    ScopedReads initial (writesSince initial current) (left ++ right) :=
  leftScope.append (rightScope.mono (writesSince_superset outside first))

end Snappy.UncompressBlock.X86_64
