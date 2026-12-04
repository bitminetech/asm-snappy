import SnappyProofs.FrameCompress.X86_64LinkedPath
import SnappyProofs.CompressBlock.X86_64ABI

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.CompressBlock.X86_64 (world)

private def admitted : Op → Bool
  | .mov .. | .movx .. | .lea .. | .cmov .. | .bin .. | .shift .. => true
  | .rot .. | .un .inc .. | .un .dec .. | .un .not .. => true
  | .push .. | .pop .. | .call (.rel _) | .ret | .jcc .. | .jmp (.rel _) => true
  | _ => false

set_option maxRecDepth 65536 in
private theorem wrapper_ops : sites.all (fun site => admitted site.instruction.op) = true := by
  decide +kernel

private theorem crc_ops :
    Snappy.Crc32c.X86_64.sites.all (fun site => admitted site.instruction.op) = true := by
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
        Flags.fromResult, shiftDirection, rotateDirection, Flags.adc, Flags.sbb]

private theorem find_site {α : Type} {read : α → Bool} {listed : Option α} {site : α}
    (f : (do let candidate ← listed; guard (read candidate); pure candidate) = some site) :
    listed = some site := by
  cases available : listed with
  | none => simp [available, Bind.bind] at f
  | some candidate =>
    cases agrees : read candidate
    · simp [available, agrees, Bind.bind, guard, failure, Alternative.failure] at f
    · simpa [available, agrees, Bind.bind, guard] using f

theorem Retired.world {base : Val} {s t : Cpu} {seen : Observation}
    (retired : Retired base s t seen) : world t = world s := by
  cases retired with
  | wrapper proof =>
    obtain ⟨site, actual, evaluated, _, _, _⟩ := proof.actual
    have row := find_site actual
    rw [← evaluated]
    exact preserves_world _ _ (List.all_eq_true.mp wrapper_ops site (List.mem_of_find?_eq_some row))
  | checksum proof _ _ =>
    obtain ⟨actual, evaluated⟩ := checksum_fetched proof
    have row := find_site actual
    rw [← evaluated]
    exact preserves_world _ _ (List.all_eq_true.mp crc_ops _ (List.mem_of_find?_eq_some row))
  | encoder proof => exact proof.world

theorem LinkedPath.world {base : Val} {s t : Cpu} {events : List Observation}
    (path : LinkedPath base s t events) : world t = world s := by
  induction path with
  | done => rfl
  | more step _ ih => exact ih.trans step.world

end Snappy.FrameCompress.X86_64
