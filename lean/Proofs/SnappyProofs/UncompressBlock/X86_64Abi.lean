import SnappyProofs.UncompressBlock.X86_64Live

namespace Snappy.UncompressBlock.X86_64

open X86

/-- Integer registers reserved by the x86-64 core convention and architectural
state that the decoder leaves alone. RSP is advanced separately by RET. -/
def preserved (state : Cpu) :=
  (state.regs.rbx, state.regs.rbp, state.regs.r12, state.regs.r13, state.regs.r14, state.regs.r15,
   state.fsBase, state.gsBase, state.xmm, state.mxcsr, state.mmx, state.flags.df)

set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
private theorem register_preserved (instruction : Instr) (state : Cpu)
    (admittedInstruction : admitted instruction = true) :
    preserved (step instruction state) = preserved state ∧
      (instruction.op = .ret ∨ (step instruction state).regs.rsp = state.regs.rsp) := by
  obtain ⟨op, len⟩ := instruction
  cases op <;> try exact False.elim (Bool.noConfusion admittedInstruction)
  case' mov size dst src =>
    cases dst
    case' reg register high =>
      cases high <;> cases register <;> try exact False.elim (Bool.noConfusion admittedInstruction)
    case' imm =>
      exact False.elim (Bool.noConfusion admittedInstruction)
  case' bin kind size dst src =>
    cases dst <;> try exact False.elim (Bool.noConfusion admittedInstruction)
    case' reg register high =>
      cases high <;> cases register <;> try exact False.elim (Bool.noConfusion admittedInstruction)
      all_goals cases kind
  case' un kind size dst =>
    cases dst <;> try exact False.elim (Bool.noConfusion admittedInstruction)
    case' reg register high =>
      cases high <;> cases register <;> try exact False.elim (Bool.noConfusion admittedInstruction)
      all_goals cases kind
  case' shift kind size dst amount =>
    cases dst <;> try exact False.elim (Bool.noConfusion admittedInstruction)
    case' reg register high =>
      cases high <;> cases register <;> try exact False.elim (Bool.noConfusion admittedInstruction)
  case' lea size dst address =>
    cases dst <;> try exact False.elim (Bool.noConfusion admittedInstruction)
  case' movx kind dstSize srcSize dst src =>
    cases dst <;> try exact False.elim (Bool.noConfusion admittedInstruction)
  case' jmp target =>
    cases target <;> try exact False.elim (Bool.noConfusion admittedInstruction)
  all_goals
    simp only [step]
    repeat' first
    | solve | exact ⟨rfl, .inr rfl⟩ | exact ⟨rfl, .inl rfl⟩ | exact ⟨True.intro, .inl True.intro⟩
    | split
    | simp only [preserved, Cpu.halt, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.writeOperand,
        Cpu.writeMem, Cpu.setRipChecked, Cpu.undefBit, Regs.set]

theorem Retired.preserved {base : Val} {event : List Access} {before after : Cpu}
    (retired : Retired base event before after) : preserved after = preserved before := by
  obtain ⟨site, known, _, _, actual⟩ := retired.selected
  rw [actual]
  exact (register_preserved _ _ (List.all_eq_true.mp image_admitted site known)).1

theorem Traced.preserved {base : Val} {start final : Cpu} {trace : List (List Access)}
    (path : Traced base trace start final) : preserved final = preserved start := by
  induction path with
  | done => rfl
  | next first _ ih => exact ih.trans first.preserved

/-- Except for RET, no allowed instruction changes the stack pointer. -/
theorem Retired.stack_unchanged {base : Val} {event : List Access} {before after : Cpu}
    (retired : Retired base event before after)
    (nonreturn : ∀ site, fetch base before = some site → site.instruction.op ≠ .ret) :
    after.regs.rsp = before.regs.rsp := by
  obtain ⟨site, fetchAt, effect, _⟩ := retired.actual
  have siteKnown : site ∈ sites := by
    let offset := (before.rip - base).toNat
    unfold fetch at fetchAt
    change ((siteAt offset).bind fun selected =>
      (guard (Site.bytesAt before.mem before.rip selected.bytes.length == selected.bytes) : Option Unit).bind fun _ =>
        some selected) = some site at fetchAt
    cases located : siteAt offset with
    | none =>
      rw [located] at fetchAt
      cases fetchAt
    | some selected =>
      have same : selected = site := by
        rw [located] at fetchAt
        simp [guard] at fetchAt
        split at fetchAt
        · exact Option.some.inj fetchAt
        · contradiction
      exact same ▸ List.mem_of_find?_eq_some located
  rw [← effect]
  exact ((register_preserved _ _ (List.all_eq_true.mp image_admitted site siteKnown)).2).resolve_left
    (nonreturn site fetchAt)


end Snappy.UncompressBlock.X86_64
