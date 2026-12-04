import SnappyProofs.UncompressBlock.RISCV64Body

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event containsOffset)
open EthLib.Networking.Snappy

theorem reference_option {call : Invocation} (entry : Entry call) :
    (modeledReference call).toOption = suffixResult call 0 ByteArray.empty call.place.source.size := by
  unfold modeledReference SnappyReference.uncompressBlock suffixResult finishDecode
  rw [List.drop_zero, ← entry.inputSize]
  cases decoded : decompressElements call.place.output.size call.place.input ByteArray.empty call.place.input.length with
  | error error => rfl
  | ok bytes =>
    change (if bytes.size == call.place.output.size then Except.ok bytes
      else Except.error SnappyReference.Refusal.corrupt).toOption = _
    by_cases full : bytes.size = call.place.output.size <;> simp [full, Except.toOption, Option.filter_some]

theorem executes {call : Invocation} (entry : Entry call) :
    ∃ next trace, trace.length ≤ instructionBound call ∧ trace = publicSchedule call.place ∧ ScopedPath call.place trace call.start.machine next.machine ∧
      Done call next (modeledReference call).toOption := by
  obtain ⟨loop, head, first⟩ := replay_prologue entry
  obtain ⟨next, tail, tailSize, tailSchedule, path, result⟩ :=
    replay_suffix entry call.place.source.size first.starts_loop (by simp)
  refine ⟨next, head ++ tail, ?_, ?_, first.execution.append path, ?_⟩
  · rw [List.length_append, first.length, instructionBound]
    omega
  · rw [first.schedule, tailSchedule, publicSchedule, suffixTape, List.drop_zero]
    rfl
  · rwa [reference_option entry]

theorem Retirement.not_from_return {call : Invocation} (entry : Entry call) {current : View}
    (regs : RegistersAgree current.machine current.registers)
    (returned : current.registers.pc = call.start.registers.reg 1) {event : Event} {next : RegisterMachine} :
    ¬Retirement call.place.code event current.machine next := by
  rintro ⟨before, site, known, agree, wherePC, _, _⟩
  have matchesPC : before.pc = current.registers.pc := Option.some.inj (agree.pc.symm.trans regs.pc)
  have size := site_offset_lt known
  have within : (codeRegion call.place.code).contains (call.place.code + BitVec.ofNat 64 site.1) 1 :=
    containsOffset (r := codeRegion call.place.code) entry.codeValid (by change site.1 + 1 ≤ 304; omega) (by decide)
  rw [← wherePC, matchesPC, returned] at within
  exact entry.linkOutside within

theorem Path.completed_unique {call : Invocation} (entry : Entry call)
    {first second : View} (firstRegs : RegistersAgree first.machine first.registers)
    (secondRegs : RegistersAgree second.machine second.registers)
    (firstPC : first.registers.pc = call.start.registers.reg 1)
    (secondPC : second.registers.pc = call.start.registers.reg 1)
    {base : RegisterMachine} {traceA traceB : List Event}
    (one : Path call.place.code traceA base first.machine)
    (two : Path call.place.code traceB base second.machine) :
    first.machine = second.machine ∧ traceA = traceB := by
  have noFirst {event : Event} {next : RegisterMachine} :
      ¬Retirement call.place.code event first.machine next := Retirement.not_from_return entry firstRegs firstPC
  have noSecond {event : Event} {next : RegisterMachine} :
      ¬Retirement call.place.code event second.machine next := Retirement.not_from_return entry secondRegs secondPC
  clear firstPC secondPC firstRegs secondRegs
  generalize leftEq : first.machine = left at one noFirst ⊢
  generalize rightEq : second.machine = right at two noSecond ⊢
  clear leftEq rightEq first second
  induction one generalizing traceB with
  | done =>
    cases two with
    | done => exact ⟨rfl, rfl⟩
    | next first _ => exact False.elim (noFirst first)
  | next first remaining ih =>
    cases two with
    | done =>
      exact False.elim (noSecond first)
    | next second tail =>
      obtain ⟨rfl, rfl⟩ := first.deterministic second
      obtain ⟨matchesMachine, matchesTrace⟩ := ih noFirst tail
      exact ⟨matchesMachine, congrArg (List.cons _) matchesTrace⟩

end Snappy.UncompressBlock.RISCV64
