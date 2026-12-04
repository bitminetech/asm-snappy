import SnappyProofs.FrameCompressSize.RISCV64Expected

noncomputable section

namespace Snappy.FrameCompressSize.RISCV64

set_option maxRecDepth 32768

open LeanRV64D LeanRV64D.Functions SnappyProofs
open SnappyProofs.RISCV64Scalar
open Snappy.CompressSize.RISCV64 (Site Site.instruction Site.offset FetchedRun)

private theorem reference_value (n : Addr) :
    SnappyReference.frameCompressSize n.toNat =
      if refused n then .error .tooLarge else .ok (total n).toNat := by
  rw [← checkedWords_agrees_with_reference n]
  by_cases early : carry n 65535#64 = true
  · simp [checkedWords, refused, early]
  · by_cases late : carry n (overhead n) = true
    · simp only [overhead, firstRound] at late
      simp [checkedWords, refused, early, overhead, firstRound, late]
    · simp only [overhead, firstRound] at late
      simp [checkedWords, refused, early, overhead, firstRound, late, total]

private theorem status_value (s : CPU) (base n : Addr) :
    (endCPU s base n).reg 10 = if refused n then 3#64 else 0#64 := by
  by_cases early : carry n 65535#64 = true
  · simp [endCPU, refused, early, returnCPU, CPU.put, CPU.reg]
  · by_cases late : carry n (overhead n) = true <;>
      simp [endCPU, refused, early, late, returnCPU, CPU.put, CPU.reg]

private theorem return_address (s : CPU) (base n : Addr) :
    (endCPU s base n).pc = s.reg 1 &&& ~~~(1 : Addr) := by
  have first := first_keeps s base n (r := 1) (by decide) (by decide)
  have second := second_keeps s base n (r := 1) (by decide) (by decide)
  unfold endCPU
  split
  · simp only [returnCPU, CPU.reg, CPU.put] at first ⊢
    rw [← first]
  · split <;> simpa [returnCPU, CPU.advance, second, CPU.put, CPU.reg] using
      congrArg (fun v => v &&& ~~~(1 : Addr)) second

private theorem member_of_path {n : Addr} {site : Site} (member : site ∈ executedSites n) :
    site ∈ instructionSites := by
  have code (s : Site) (h : s ∈ imageSetup ∨ s ∈ imageFirstBranch ∨ s ∈ imageOverhead ∨
      s ∈ imageSecondBranch ∨ s ∈ imageStore ∨ s ∈ imageSuccess ∨ s ∈ imageRefusal) : s ∈ instructionSites := by
    simp only [imageSetup, imageFirstBranch, imageOverhead, imageSecondBranch, imageStore, imageSuccess,
      imageRefusal] at h
    rcases h with inside | inside | inside | inside | inside | inside | inside
    · exact List.mem_of_mem_take inside
    · simp only [List.mem_singleton] at inside
      subst s
      exact List.getElem_mem (by decide)
    · exact List.mem_of_mem_drop (List.mem_of_mem_take inside)
    · simp only [List.mem_singleton] at inside
      subst s
      exact List.getElem_mem (by decide)
    · simp only [List.mem_singleton] at inside
      subst s
      exact List.getElem_mem (by decide)
    · exact List.mem_of_mem_drop (List.mem_of_mem_take inside)
    · exact List.mem_of_mem_drop inside
  apply code
  unfold executedSites at member
  have h := List.mem_append.mp member
  rcases h with h | h
  · rcases List.mem_append.mp h with inside | inside
    · exact Or.inl inside
    · exact Or.inr (Or.inl inside)
  · by_cases early : carry n 65535#64 = true
    · simp only [early, ite_true] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · rw [ite_eq_right early] at h
      rcases List.mem_append.mp h with setup | finish
      · rcases List.mem_append.mp setup with inside | inside
        · exact Or.inr (Or.inr (Or.inl inside))
        · exact Or.inr (Or.inr (Or.inr (Or.inl inside)))
      · by_cases late : carry n (overhead n) = true
        · simp only [late, ite_true] at finish
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr finish)))))
        · rw [ite_eq_right late] at finish
          rcases List.mem_append.mp finish with inside | inside
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl inside))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl inside)))))

private theorem as_fetched_path {base : Addr} {start final : RegisterMachine} {rows : List Site}
    (run : FetchedRun base start rows final) : FetchedPath (observe base) start rows final := by
  induction rows generalizing start with
  | nil => exact run
  | cons row tail ih =>
    obtain ⟨after, pc, retired, next⟩ := run
    exact ⟨after, pc, retired, ih next⟩

private def traceFor (start : CallState) : List Observation :=
  (executedSites (count start)).map (observe start.place.code)

private theorem trace_limit (start : CallState) : (traceFor start).length ≤ 13 := by
  simp only [traceFor, List.length_map, executedSites]
  split
  · decide
  · split <;> decide

private theorem run_canonical {start : CallState} (entry : CallEntry start) :
    ∃ finish, Runs start finish (traceFor start).length (traceFor start) ∧
      readGpr finish.machine 10 = some (if refused (count start) then 3#64 else 0#64) ∧
      finish.machine.mem = endPhysicalRAM start.machine start.place.output (count start) ∧
      ABI start finish ∧ Effects start finish := by
  have stage : Stage start.machine start.machine start.memory start.cpu :=
    ⟨entry.view, fun _ _ => rfl, entry.ram⟩
  have separate := entry.codeDisjoint
  rw [← entry.outputArg] at separate
  have store (state : RegisterMachine) (cpu : CPU) (same : SystemRegistersAgree start.machine state)
      (address : cpu.reg 11 = start.cpu.reg 11) : OutputGrant state cpu :=
    entry.storeGrant state cpu same (address.trans entry.outputArg)
  obtain ⟨machine, fetched, final, memory⟩ := replay_invocation start.machine start.cpu start.memory
    start.place.code stage entry.pc entry.headerLoad entry.image entry.profile entry.bare separate store
  let finish : CallState :=
    ⟨start.place, endCPU start.cpu start.place.code (count start), machine,
      endMemory start.memory start.place.output (count start)⟩
  have returns : machine.regs.get? .PC = some start.place.returnPC := by
    rw [final.view.pc, return_address, entry.link, entry.linkAligned]
  have completed := FetchedPath.to_completed (observe start.place.code) (as_fetched_path fetched)
    (fun row inside => entry.linkOutside row (member_of_path inside)) returns
  refine ⟨finish, ⟨rfl, rfl, completed⟩, ?_, ?_, ⟨returns, ?_⟩, final.same⟩
  · exact (final.view.gprs 10).trans (congrArg some (status_value start.cpu start.place.code (count start)))
  · simpa only [finish, entry.outputArg, count] using memory
  · intro r other notStatus notCount
    exact (final.view.gprs r).trans ((congrArg some (end_keeps start.cpu start.place.code (count start)
      other notCount notStatus)).trans (entry.view.gprs r).symm)

private theorem run_post {start finish : CallState} {steps : Nat} {trace : List Observation}
    (entry : CallEntry start) (run : Runs start finish steps trace) :
    trace = traceFor start ∧
      readGpr finish.machine 10 = some (if refused (count start) then 3#64 else 0#64) ∧
      finish.machine.mem = endPhysicalRAM start.machine start.place.output (count start) ∧
      ABI start finish ∧ Effects start finish := by
  obtain ⟨witness, valid, status, memory, abi, effects⟩ := run_canonical entry
  obtain ⟨traced, final⟩ := CompletedPath.deterministic run.2.2 valid.2.2
  exact ⟨traced, final.symm ▸ status, final.symm ▸ memory,
    by simpa only [ABI, final] using abi, by simpa only [Effects, final] using effects⟩

private theorem correct_call {start finish : CallState} {steps : Nat} {trace : List Observation}
    (entry : CallEntry start) (run : Runs start finish steps trace) : steps ≤ 13 ∧
    ReferencePost start finish ∧ Footprint start finish trace ∧ ABI start finish ∧ Effects start finish := by
  obtain ⟨seen, status, bytes, abi, effects⟩ := run_post entry run
  refine ⟨by rw [run.2.1, seen]; exact trace_limit start, ?_, ⟨?_, ?_⟩, abi, effects⟩
  · unfold ReferencePost
    rw [reference_value]
    cases failure : refused (count start) with
    | false =>
      simp only [failure, Bool.false_eq_true, ite_false] at status
      exact ⟨status, by simpa only [endPhysicalRAM, failure, Bool.false_eq_true, ite_false,
        BitVec.ofNat_toNat, BitVec.setWidth_eq] using bytes⟩
    | true =>
      simp only [failure, ite_true] at status
      exact ⟨status, by simpa only [endPhysicalRAM, failure, ite_true] using bytes⟩
  · intro event found
    rw [seen, traceFor, List.mem_map] at found
    obtain ⟨row, live, identity⟩ := found
    exact ⟨row, member_of_path live, identity.symm⟩
  · intro addr outside
    rw [bytes, endPhysicalRAM]
    split
    · rfl
    · apply putByteList_lookup_outside
      intro pair member
      rw [storeBytes, List.mem_ofFn] at member
      obtain ⟨i, rfl⟩ := member
      exact outside i.val i.isLt

private theorem public_call {a b af bf : CallState} {l r : Nat} {x y : List Observation}
    (left : CallEntry a) (right : CallEntry b) (same : PublicEq a b)
    (runA : Runs a af l x) (runB : Runs b bf r y) : l = r ∧ x = y := by
  have trace : traceFor a = traceFor b := by rw [traceFor, traceFor, same.1, same.2]
  have equalTrace := (run_post left runA).1.trans (trace.trans (run_post right runB).1.symm)
  exact ⟨runA.2.1.trans ((congrArg List.length equalTrace).trans runB.2.1.symm), equalTrace⟩

private theorem isolated_call {a b af bf : CallState} {l r : Nat} {x y : List Observation}
    (left : CallEntry a) (right : CallEntry b) (same : PublicEq a b)
    (runA : Runs a af l x) (runB : Runs b bf r y) : l = r ∧ x = y ∧ OutcomeEq af bf := by
  obtain ⟨len, trace⟩ := public_call left right same runA runB
  obtain ⟨_, statusA, memoryA, _, _⟩ := run_post left runA
  obtain ⟨_, statusB, memoryB, _, _⟩ := run_post right runB
  have place := congrArg Placement.output same.1
  rw [← same.2] at statusB
  rw [← same.2, ← place] at memoryB
  refine ⟨len, trace, statusA.trans statusB.symm, ?_⟩
  intro ok i
  have noFailure : refused (count a) = false := by
    cases failure : refused (count a) with
    | false => rfl
    | true =>
      rw [ok, failure, ite_eq_left rfl] at statusA
      exact False.elim ((by decide +kernel : (0#64 : Addr) ≠ 3#64) (Option.some.inj statusA))
  rw [runA.1, runB.1, ← place, memoryA, memoryB]
  simp only [endPhysicalRAM, noFailure, Bool.false_eq_true, ite_false, writeSize]
  apply putByteList_agrees_at_store
  refine ⟨(total (count a)).extractLsb' (8 * i.val) 8, ?_⟩
  rw [storeBytes, List.mem_ofFn]
  exact ⟨i, rfl⟩

theorem verified : Equal contract where
  terminates start entry := by
    obtain ⟨finish, runs, _, _, _, _⟩ := run_canonical entry
    exact ⟨finish, (traceFor start).length, traceFor start, runs⟩
  correct := correct_call
  publicTrace := public_call
  isolated := isolated_call

end Snappy.FrameCompressSize.RISCV64

namespace RISCV64.snappy_frame_compress_size

theorem equal : Snappy.FrameCompressSize.RISCV64.expected := Snappy.FrameCompressSize.RISCV64.verified

end RISCV64.snappy_frame_compress_size
