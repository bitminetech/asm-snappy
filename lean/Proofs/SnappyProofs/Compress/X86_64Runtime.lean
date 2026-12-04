import SnappyProofs.Compress.X86_64Path
import SnappyProofs.CompressBlock.X86_64ABI

namespace Snappy.Compress.X86_64
open X86
open Snappy.CompressBlock.X86_64 (world)

private def admitted : Op → Bool
  | .mov .. | .movx .. | .lea .. | .cmov .. | .bin .. | .shift .. | .imulr .. => true
  | .rot .. | .un .inc .. | .un .dec .. | .un .not .. => true
  | .push .. | .pop .. | .call (.rel _) | .ret | .jcc .. | .jmp (.rel _) => true
  | _ => false

set_option maxRecDepth 65536 in
private theorem wrapper_ops : sites.all (fun site => admitted site.instruction.op) = true := by
  decide +kernel

private theorem shiftDirection (kind : ShiftKind) (width : Size) (a result : Val)
    (count : Nat) (cf ofl af : Bool) (flags : Flags) :
    (Flags.shiftFlags kind width a result count cf ofl af flags).df = flags.df := rfl

private theorem rotateDirection (kind : RotKind) (width : Size) (a result : Val) (count masked : Nat)
    (overflow : Bool) (flags : Flags) :
    (Flags.rotFlags kind width a result count masked overflow flags).df = flags.df := rfl

set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
private theorem preserves_world (instruction : Instr) (s : Cpu)
    (allowed : admitted instruction.op = true) : world (step instruction s) = world s := by
  obtain ⟨op, len⟩ := instruction
  cases op <;> try exact False.elim (Bool.noConfusion allowed)
  case' bin kind _ _ _ => cases kind
  case' un kind _ _ => cases kind <;> try exact False.elim (Bool.noConfusion allowed)
  case' jmp dest => cases dest <;> try exact False.elim (Bool.noConfusion allowed)
  case' call dest => cases dest <;> try exact False.elim (Bool.noConfusion allowed)
  all_goals
    simp only [step]
    repeat' first
    | rfl
    | split
    | simp only [world, Cpu.halt, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.writeOperand,
        Cpu.writeMem, Cpu.setRipChecked, Cpu.undefBit, Cpu.push, Cpu.popValue, Regs.set,
        Oracle.draw, Flags.add, Flags.sub, Flags.logic, Flags.inc, Flags.dec,
        Flags.fromResult, shiftDirection, rotateDirection, Flags.mulFlags, Flags.adc, Flags.sbb]

private theorem find_site {α : Type} {read : α → Bool} {listed : Option α} {site : α}
    (f : (do let candidate ← listed; guard (read candidate); pure candidate) = some site) :
    listed = some site := by
  cases available : listed with
  | none => simp [available, Bind.bind] at f
  | some candidate =>
    cases agrees : read candidate
    · simp [available, agrees, Bind.bind, guard, failure, Alternative.failure] at f
    · simpa [available, agrees, Bind.bind, guard] using f

theorem Retired.world {base : Val} {s t : Cpu} {events : List Snappy.CompressBlock.X86_64.Access}
    (r : Retired base s t events) : world t = world s := by
  have actual := r.actual
  unfold linkedStep at actual
  cases found : fetch base s with
  | some site =>
    rw [found] at actual
    have result := (Prod.mk.inj (Option.some.inj actual)).1
    rw [← result]
    have row := find_site found
    exact preserves_world _ _ (List.all_eq_true.mp wrapper_ops site (List.mem_of_find?_eq_some row))
  | none =>
    rw [found] at actual
    cases raw : Block.fetch (blockBase base) s with
    | none => simp [raw] at actual
    | some site =>
      rw [raw] at actual
      have result := (Prod.mk.inj (Option.some.inj actual)).1
      exact Snappy.CompressBlock.X86_64.Retirement.world ⟨raw, result, r.running, r.live⟩

theorem Path.world {base : Val} {s t : Cpu} {n : Nat} {events : List Snappy.CompressBlock.X86_64.Access}
    (path : Path base s t n events) : world t = world s := by
  induction path with
  | done => rfl
  | more step _ ih => exact ih.trans step.world

end Snappy.Compress.X86_64
