import SnappyProofs.FrameUncompress.X86_64Entry

namespace Snappy.FrameUncompress.X86_64

open X86

def environment (s : Cpu) := (s.flags.df, s.xmm, s.mmx, s.mxcsr, s.fsBase, s.gsBase)

private def scalarInstruction (i : Instr) : Bool :=
  match i.op with
  | .mov .. | .bin .. | .un .. | .shift .. | .rot .. | .lea .. | .push .. | .pop .. |
      .jmp .. | .jcc .. | .call .. | .movx .. | .ret => true
  | _ => false

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 10000000 in
private theorem stepEnvironment (i : Instr) (s : Cpu) (scalar : scalarInstruction i = true) :
    environment (step i s) = environment s := by
  obtain ⟨op, len⟩ := i
  cases op <;> try exact False.elim (Bool.noConfusion scalar)
  case' bin kind size dst src =>
    cases kind <;> cases dst
  case' un kind size dst =>
    cases kind <;> cases dst
  case' mov size dst src => cases dst
  case' shift kind size dst amt => cases dst
  case' rot kind size dst amt => cases dst
  case' pop size dst => cases dst
  case' jmp target => cases target
  case' call target => cases target
  all_goals
    simp only [step]
    repeat' first
    | rfl
    | split
    | unfold Flags.shiftFlags
    | unfold Flags.rotFlags
    | simp (config := { failIfUnchanged := true }) only [environment, Cpu.halt, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.writeOperand,
        Cpu.writeMem, Cpu.setRipChecked, Cpu.undefBit, Cpu.push,
        Flags.add, Flags.sub, Flags.adc, Flags.sbb, Flags.inc, Flags.dec, Flags.neg, Flags.logic,
        Flags.fromResult]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
private theorem scalarImages :
    sites.all (fun site => scalarInstruction site.instruction) = true ∧
    Snappy.ReadLength.X86_64.sites.all (fun site => scalarInstruction site.instruction) = true ∧
    Snappy.UncompressBlock.X86_64.sites.all (fun site => scalarInstruction site.instruction) = true ∧
    Snappy.Crc32c.X86_64.sites.all (fun site => scalarInstruction site.instruction) = true := by decide +kernel

private theorem guardedLookup {α : Type} {found : Option α} {keep : α → Bool} {value : α}
    (h : (found.bind fun candidate => (guard (keep candidate) : Option Unit).bind fun _ =>
      some candidate) = some value) :
    found = some value := by
  cases found with
  | none => cases h
  | some candidate =>
    simp only [Option.bind, guard] at h
    split at h
    · contradiction
    · exact h

private theorem linkedScalar {base : Val} {s : Cpu} {i : Instr} {row : List Snappy.ReadLength.X86_64.Access}
    (found : linkedFetch base s = some (i, row)) : scalarInstruction i = true := by
  unfold linkedFetch at found
  split at found
  · rename_i site atSite
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj found)
    have known := List.mem_of_find?_eq_some (guardedLookup atSite)
    exact List.all_eq_true.mp scalarImages.1 site known
  · split at found
    · rename_i site atSite
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj found)
      have known := List.mem_of_find?_eq_some (guardedLookup atSite)
      exact List.all_eq_true.mp scalarImages.2.1 site known
    · split at found
      · rename_i site atSite
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj found)
        have known := List.mem_of_find?_eq_some (guardedLookup atSite)
        exact List.all_eq_true.mp scalarImages.2.2.1 site known
      · cases atSite : Snappy.Crc32c.X86_64.fetch (crcBase base) s with
        | none =>
          rw [atSite] at found
          cases found
        | some site =>
          rw [atSite] at found
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj found)
          have known := List.mem_of_find?_eq_some (guardedLookup atSite)
          exact List.all_eq_true.mp scalarImages.2.2.2 site known

theorem Path.environment {base : Val} {trace : List (List Snappy.ReadLength.X86_64.Access)} {s final : Cpu}
    (execution : Path base trace s final) : environment final = environment s := by
  induction execution with
  | done => rfl
  | step retired _ ih =>
    obtain ⟨_, found, rfl⟩ := retired.execution
    exact ih.trans (stepEnvironment _ _ (linkedScalar found))

theorem Path.direction {base : Val} {trace : List (List Snappy.ReadLength.X86_64.Access)} {s final : Cpu}
    (execution : Path base trace s final) : final.flags.df = s.flags.df :=
  congrArg Prod.fst execution.environment

end Snappy.FrameUncompress.X86_64
