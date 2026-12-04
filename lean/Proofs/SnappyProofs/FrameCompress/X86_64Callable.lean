import SnappyProofs.FrameCompress.X86_64Success

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.CompressBlock.X86_64 (ContainsByte stackPrivate saves_only_stack saves_preserve_word world)

private theorem Entry.save_within {s : Invocation} (entry : Entry s) {a : Val}
    (saved : stackPrivate s.cpu a) : s.place.stack.contains a := by
  obtain ⟨i, hi, addr⟩ := saved
  change i < 56 at hi
  change a = s.cpu.regs.rsp - 56#64 + BitVec.ofNat 64 i at addr
  refine ⟨96 + i, by change _ < 152; omega, ?_⟩
  change a = s.place.entryStack - 152#64 + BitVec.ofNat 64 (96 + i)
  rw [addr, entry.stack, BitVec.ofNat_add, ← BitVec.add_assoc]
  have offset (sp : Val) : sp - 152#64 + 96#64 = sp - 56#64 := by bv_omega
  exact congrArg (fun a : Val => a + BitVec.ofNat 64 i) (offset s.place.entryStack).symm

private theorem replay_rejection {s : Invocation} {prepared : Cpu} (entry : Entry s)
    (header : PrefixResult s prepared) (head : LocalPath s.place.code s.cpu prepared (prefixTrace s))
    (refused : refuses s.place) :
    ∃ finish trace, LinkedPath s.place.code s.cpu finish trace ∧ trace.length ≤ bound s ∧
      reference s (withCpu s finish) ∧ abi s (withCpu s finish) ∧ effects s (withCpu s finish) ∧
      (∀ address, ¬s.place.stack.contains address → finish.mem.read address = s.cpu.mem.read address) ∧
      trace.map Observation.accesses = prefixTrace s ++ refusalTrace s := by
  obtain ⟨finish, tail, denied⟩ := replay_refusal entry header refused
  obtain ⟨trace, linked, seen⟩ := (head.append tail).linked
  have count := congrArg List.length seen
  rw [List.length_map] at count
  have environment := linked.world
  have capacity : finish.mem.readSize .q s.place.target = s.cpu.mem.readSize .q s.place.target := by
    rw [denied.memory]
    apply saves_preserve_word
    intro i hi affected
    have there : s.place.output.contains (s.place.target + BitVec.ofNat 64 i) :=
      ⟨i, by change i < max s.place.outputCapacity 8; omega, rfl⟩
    exact entry.separatedStack s.place.output (by simp) _ (entry.save_within affected) there
  have stops : trace.length ≤ bound s := by
    have first := prefix_cost s
    rw [count, List.length_append]
    change (prefixTrace s).length + 9 ≤ _
    change _ ≤ 64 + maxPerChunk * s.place.input.size
    omega
  have result : reference s (withCpu s finish) := ⟨capacity, .inl ⟨refused, denied.status⟩⟩
  have saves : abi s (withCpu s finish) :=
    ⟨denied.pc, denied.sp, denied.live, congrArg (fun p => p.2.2.2.2.2.1) environment,
      denied.rbx, denied.rbp, denied.r12, denied.r13, denied.r14, denied.r15⟩
  have h : effects s (withCpu s finish) :=
    ⟨rfl, congrArg (fun p => p.2.2.1) environment, congrArg (fun p => p.2.2.2.2.1) environment,
      congrArg (fun p => p.2.2.2.1) environment, congrArg Prod.fst environment, congrArg (fun p => p.2.1) environment⟩
  refine ⟨finish, trace, linked, stops, result, saves, h, ?_, seen⟩
  intro address away
  rw [denied.memory]
  exact saves_only_stack _ _ (fun hit => away (entry.save_within hit))

structure FunctionalCall (s t : Invocation) (trace : List Observation) : Prop where
  execution : completed s t trace.length trace
  budget : trace.length ≤ bound s
  reference : reference s t
  abi : abi s t
  effects : effects s t
  unchanged : ∀ address, ¬writes s address → t.cpu.mem.read address = s.cpu.mem.read address
  refused : capacityRefused s → ∀ address, ¬s.place.stack.contains address →
    t.cpu.mem.read address = s.cpu.mem.read address
  schedule :
    (capacityRefused s ∧ trace.map Observation.accesses = prefixTrace s ++ refusalTrace s) ∨
    (¬capacityRefused s ∧ SuccessSchedule s t.cpu trace)

theorem frame_compress_call {s : Invocation} (entry : Entry s) :
    ∃ finish trace, FunctionalCall s finish trace := by
  obtain ⟨prepared, head, prefixFacts⟩ := replay_prefix entry
  have outside : s.cpu.rip ≠ s.place.caller := by
    intro eq
    apply entry.outsideReturn s.place.wrapper (by simp [Placement.codeRegions])
    exact ⟨0, by change 0 < 478; decide, by simpa [Placement.wrapper] using eq.symm.trans entry.pc⟩
  by_cases rejected : refuses s.place
  · obtain ⟨finish, trace, path, budget, result, saved, effects, untouched, schedule⟩ :=
      replay_rejection entry prefixFacts head rejected
    have pc : finish.rip = s.place.caller := saved.1
    exact ⟨withCpu s finish, trace, ⟨⟨rfl, rfl, path.complete entry outside pc⟩, budget, result, saved, effects,
      fun a disjoint => untouched a (fun h => disjoint (Or.inl h)), fun _ => untouched, .inl ⟨rejected, schedule⟩⟩⟩
  · obtain ⟨finish, trace, path, budget, result, saved, effects, untouched, schedule⟩ :=
      replay_success entry prefixFacts head rejected
    have pc : finish.rip = s.place.caller := saved.1
    exact ⟨withCpu s finish, trace, ⟨⟨rfl, rfl, path.complete entry outside pc⟩, budget, result, saved, effects,
      untouched, (fun refusal => (rejected refusal).elim), .inr ⟨rejected, schedule⟩⟩⟩

theorem functional_determinism {s finish : Invocation} {n : Nat} {trace : List Observation}
    (entry : Entry s) (observed : completed s finish n trace) :
    n = trace.length ∧ FunctionalCall s finish trace := by
  obtain ⟨model, logged, proof⟩ := frame_compress_call entry
  obtain ⟨cpu, count, events⟩ := proof.execution.2.2.deterministic observed.2.2
  cases events
  have same : model = finish := by
    have place := proof.execution.1.trans observed.1.symm
    have ram := proof.execution.2.1.trans observed.2.1.symm
    cases model
    cases finish
    simp_all
  subst model
  exact ⟨count.symm, proof⟩

end Snappy.FrameCompress.X86_64
