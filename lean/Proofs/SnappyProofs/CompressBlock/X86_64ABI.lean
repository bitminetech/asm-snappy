import SnappyProofs.CompressBlock.X86_64Machine

namespace Snappy.CompressBlock.X86_64

open X86

/-- The scalar leaf leaves all vector and floating-point state,
thread bases, and the direction flag alone. The oracle cursor may
advance at instructions with architecturally undefined flags. -/
def world (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df, s.oracle.bits)

set_option maxRecDepth 32768 in
theorem Retirement.linked {base : Val} {site : Site} {s t : Cpu}
    (retired : Retirement base site s t) : site ∈ sites := by
  let offset := (s.rip - base).toNat
  have actual := retired.fetched
  change ((siteAt offset).bind fun candidate =>
    (guard (Site.bytesAt s.mem s.rip candidate.bytes.length == candidate.bytes) : Option Unit).bind
      fun _ => some candidate) = some site at actual
  cases found : siteAt offset with
  | none =>
    rw [found] at actual
    cases actual
  | some candidate =>
    have same : candidate = site := by
      rw [found] at actual
      simp [guard] at actual
      split at actual
      · exact Option.some.inj actual
      · cases actual
    exact same ▸ List.mem_of_find?_eq_some found

private theorem shiftDirection (k : ShiftKind) (size : Size) (a result : Val)
    (count : Nat) (cf ofl af : Bool) (flags : Flags) :
    (Flags.shiftFlags k size a result count cf ofl af flags).df = flags.df := rfl

set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
private theorem preserves_world (instruction : Instr) (s : Cpu)
    (allowed : admitted instruction.op = true) : world (step instruction s) = world s := by
  obtain ⟨op, len⟩ := instruction
  cases op <;> try exact False.elim (Bool.noConfusion allowed)
  case' bin kind _ dst src => cases kind
  case' un kind _ dst => cases kind <;> try exact False.elim (Bool.noConfusion allowed)
  case' jmp t => cases t <;> try exact False.elim (Bool.noConfusion allowed)
  all_goals
    simp only [step]
    repeat' first
    | rfl
    | split
    | simp only [world, Cpu.halt, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.writeOperand,
        Cpu.writeMem, Cpu.setRipChecked, Cpu.undefBit, Cpu.push, Cpu.popValue, Regs.set,
        Oracle.draw, Flags.add, Flags.sub, Flags.logic, Flags.inc, Flags.dec,
        Flags.fromResult, shiftDirection, Flags.mulFlags, Flags.adc, Flags.sbb]

theorem Retirement.world {base : Val} {site : Site} {s t : Cpu}
    (retired : Retirement base site s t) : world t = world s := by
  rw [← retired.evaluated]
  exact preserves_world _ _ (List.all_eq_true.mp linked_admitted site retired.linked)

theorem Invocation.world {base : Val} {s t : Cpu} {count : Nat} {trace : List Access}
    (run : Invocation base s t count trace) : world t = world s := by
  induction run with
  | returned last _ => exact last.world
  | executed first _ _ rest => exact rest.trans first.world

end Snappy.CompressBlock.X86_64
