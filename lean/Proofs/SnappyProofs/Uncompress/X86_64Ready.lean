import SnappyProofs.Uncompress.X86_64GuardReplay
import SnappyProofs.Uncompress.X86_64ReaderReturn
import SnappyProofs.Uncompress.X86_64MachineFrame
import SnappyProofs.ReadLength

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access CallState containsOffset distinctAddresses)
open Snappy.GetUncompressedLength.X86_64 (readWordOfBytes sameMachineFrame)

theorem capacity_word {start : Invocation} {finish : CallState} (entry : Entry start)
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart start) finish) :
    finish.cpu.mem.readSize .q start.place.output = start.cpu.mem.readSize .q start.place.output := by
  rw [readerMemory entry reference]
  apply readWordOfBytes
  intro byte valid
  apply stack_store_outside entry (returnedWriteBounds start)
  intro overlap
  have inside := containsOffset entry.outputValid (offset := byte) (width := 1)
    (by change byte + 1 ≤ max 8 start.place.capacity; omega) (by decide)
  exact distinctAddresses (entry.stackSeparate start.place.outputRegion (by simp)) overlap inside

structure GuardReady (start : Invocation) (finish : CallState) (cpu : Cpu) (n used : Nat) : Prop where
  pc : cpu.rip = start.place.code + 70#64
  running : cpu.ms = none
  stack : cpu.regs.rsp = start.place.slot 8
  destination : cpu.regs.rbx = start.place.output
  declared : cpu.regs.rax = BitVec.ofNat 64 n
  consumed : cpu.regs.rcx = BitVec.ofNat 64 used
  capacity : 24 + n ≤ start.place.capacity
  memory : cpu.mem = finish.cpu.mem
  canonical : cpu = lengthDecision (fixedDecision (limitInputs (readerDecision finish.cpu)))

inductive GuardRoute (start : Invocation) (finish : CallState) (cpu : Cpu) : Prop where
  | corrupt (parsed : SnappyReference.readLength start.place.bytes = none)
      (pc : cpu.rip = start.place.code + 137#64) (status : cpu.regs.rax = 2#64) : GuardRoute start finish cpu
  | short {n used : Nat} (parsed : SnappyReference.readLength start.place.bytes = some (n, used))
      (capacity : start.place.capacity < 24 + n) (pc : cpu.rip = start.place.code + 132#64) :
      GuardRoute start finish cpu
  | decode {n used} (parsed : SnappyReference.readLength start.place.bytes = some (n, used))
      (ready : GuardReady start finish cpu n used) : GuardRoute start finish cpu

def guardTraceExpected (s : Invocation) (returned : Cpu) : List (List Access) :=
  let checked := readerDecision returned
  let inputs := limitInputs checked
  let fixed := fixedDecision inputs
  readerCheckTrace returned ++
    match SnappyReference.readLength s.place.bytes with
    | none => []
    | some _ => inputTrace checked ++ fixedTrace inputs ++
        if s.place.capacity < 24 then [] else lengthTrace fixed

structure GuardRun (start : Invocation) (reader : CallState) (finish : Cpu) (trace : List (List Access)) : Prop where
  replay : Path start.place.code trace reader.cpu finish
  route : GuardRoute start reader finish
  running : finish.ms = none
  stack : finish.regs.rsp = start.place.slot 8
  destination : finish.regs.rbx = start.place.output
  memory : finish.mem = reader.cpu.mem
  frame : sameMachineFrame reader.cpu finish
  bound : trace.length ≤ 9
  shape : trace = guardTraceExpected start reader.cpu

private theorem wrapper_mapped {s : Invocation} (entry : Entry s) {offset : Nat}
    (inside : offset < 143) : canonical (s.place.code + BitVec.ofNat 64 offset) = true :=
  entry.layout.wrapperValid.2 offset inside

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem replay_guards {start : Invocation} {finish : CallState} {count : Nat} {trace : List (List Access)}
    (entry : Entry start) (reader : ReadTransition start finish count trace) :
    ∃ next events, GuardRun start finish next events := by
  let checked := readerDecision finish.cpu
  let inputs := limitInputs checked
  let fixed := fixedDecision inputs
  let compared := lengthDecision fixed
  obtain ⟨stack, destination, callReturn⟩ := readerKeepsAddresses entry reader.abi
  have live := reader.live.2.2.2.1
  have loaded := readerKeepsImage entry reader.reference
  have testTarget : canonical (finish.cpu.rip + 96#64) = true := by
    rw [callReturn]
    simpa [BitVec.add_assoc] using wrapper_mapped entry (offset := 137) (by decide)
  have test := reader_decision_effect finish.cpu live testTarget
  have front := replay_reader_check live callReturn loaded testTarget
  have testFrame : sameMachineFrame finish.cpu checked :=
    status_machine_frame finish.cpu 91#64 live (by simpa [BitVec.add_assoc] using testTarget)
  have testStack : checked.regs.rsp = start.place.slot 8 := (congrArg Regs.rsp test.2.2.1).trans stack
  have testDest : checked.regs.rbx = start.place.output := (congrArg Regs.rbx test.2.2.1).trans destination
  have testStatus : checked.regs.rax = finish.cpu.regs.rax := congrArg Regs.rax test.2.2.1
  have testMemory : checked.mem = finish.cpu.mem := test.2.2.2
  cases parsed : SnappyReference.readLength start.place.bytes with
  | none =>
    have spec := reader.reference
    simp only [Snappy.ReadLength.X86_64.callReference, readerStart, readerState, parsed] at spec
    have bad : finish.cpu.regs.rax = 2#64 := spec.1
    have rejected : checked.rip = start.place.code + 137#64 := by
      rw [show checked.rip = _ from test.2.1, bad, ite_eq_right (by decide : (2#64 : Val) ≠ 0#64),
        callReturn, BitVec.add_assoc]
      rfl
    exact ⟨checked, _, ⟨front, .corrupt parsed rejected (testStatus.trans bad),
      test.1, testStack, testDest, testMemory, testFrame, by change 2 ≤ 9; decide, by simp [guardTraceExpected, parsed]⟩⟩
  | some pair =>
    obtain ⟨n, used⟩ := pair
    obtain ⟨status, declared, consumed⟩ := readerValues entry parsed reader.reference
    have accepted : checked.rip = start.place.code + 46#64 := by
      rw [show checked.rip = _ from test.2.1, status, ite_eq_left rfl, callReturn, BitVec.add_assoc]
      rfl
    have limits := limits_effect checked test.1
    rcases limits with ⟨inputLive, inputRip, inputStack, inputDest, lengthWord, usedWord, capWord, inputMemory⟩
    have inputPc : inputs.rip = start.place.code + 59#64 := by
      rw [show inputs.rip = _ from inputRip, accepted, BitVec.add_assoc]
      rfl
    have inputMem : inputs.mem = finish.cpu.mem := inputMemory.trans testMemory
    have inputLength : inputs.regs.rax = BitVec.ofNat 64 n := by
      rw [show inputs.regs.rax = _ from lengthWord, testMemory, testStack, slot_add start.place 8 16, declared]
    have inputUsed : inputs.regs.rcx = BitVec.ofNat 64 used := by
      rw [show inputs.regs.rcx = _ from usedWord, testMemory, testStack, slot_add start.place 8 24, consumed]
    have inputCap : inputs.regs.rdx.toNat = start.place.capacity := by
      rw [show inputs.regs.rdx = _ from capWord, testMemory, testDest, capacity_word entry reader.reference, entry.capacityWord]
    have checks := front.append (replay_limits test.1 accepted (testMemory.symm ▸ loaded))
    have shortTarget : canonical (inputs.rip + 73#64) = true := by
      rw [inputPc]
      simpa [BitVec.add_assoc] using wrapper_mapped entry (offset := 132) (by decide)
    have fixedCheck := fixed_decision_effect inputs inputLive shortTarget
    have fixedPath := replay_fixed inputLive inputPc (inputMem.symm ▸ loaded) shortTarget
    have guardTrace := checks.append fixedPath
    have fixedFrame := (testFrame.trans (limit_machine_frame checked test.1)).trans
      (fixed_machine_frame inputs inputLive shortTarget)
    have fixedStack := fixedCheck.2.2.1.trans (inputStack.trans testStack)
    have fixedDest := fixedCheck.2.2.2.1.trans (inputDest.trans testDest)
    have fixedMem := fixedCheck.2.2.2.2.2.2.2.trans inputMem
    by_cases shallow : start.place.capacity < 24
    · have refused : fixed.rip = start.place.code + 132#64 := by
        rw [show fixed.rip = _ from fixedCheck.2.1, inputCap, ite_eq_left shallow, inputPc, BitVec.add_assoc]
        rfl
      exact ⟨fixed, _, ⟨guardTrace, .short parsed (by omega) refused, fixedCheck.1, fixedStack, fixedDest, fixedMem, fixedFrame, by change 7 ≤ 9; decide,
        by simp [guardTraceExpected, parsed, shallow, checked, inputs, List.append_assoc]⟩⟩
    · have enough : (24#64 : Val).toNat ≤ inputs.regs.rdx.toNat := by rw [inputCap]; change 24 ≤ start.place.capacity; omega
      have lengthPc : fixed.rip = start.place.code + 65#64 := by
        rw [show fixed.rip = _ from fixedCheck.2.1, inputCap, ite_eq_right shallow, inputPc, BitVec.add_assoc]
        rfl
      have remain : fixed.regs.rdx.toNat = start.place.capacity - 24 := by
        rw [show fixed.regs.rdx = _ from fixedCheck.2.2.2.2.2.2.1, BitVec.toNat_sub_of_le enough, inputCap]
        rfl
      have n64 : (BitVec.ofNat 64 n).toNat = n := by
        have bound := (Snappy.ReadLength.reference_result_invariants parsed).1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have limit : fixed.regs.rax.toNat = n := by
        rw [show fixed.regs.rax = _ from fixedCheck.2.2.2.2.1, inputLength, n64]
      have target : canonical (fixed.rip + 67#64) = true := by
        rw [lengthPc]
        simpa [BitVec.add_assoc] using wrapper_mapped entry (offset := 132) (by decide)
      have length := length_decision_effect fixed fixedCheck.1 target
      have rest := replay_length fixedCheck.1 lengthPc (fixedMem.symm ▸ loaded) target
      have finalFrame := fixedFrame.trans (length_machine_frame fixed fixedCheck.1 target)
      have finalStack := (congrArg Regs.rsp length.2.2.1).trans fixedStack
      have finalDest := (congrArg Regs.rbx length.2.2.1).trans fixedDest
      have finalMem := length.2.2.2.trans fixedMem
      by_cases low : start.place.capacity - 24 < n
      · have refused : compared.rip = start.place.code + 132#64 := by
          rw [show compared.rip = _ from length.2.1, remain, limit, ite_eq_left low, lengthPc, BitVec.add_assoc]
          rfl
        exact ⟨compared, _, ⟨guardTrace.append rest, .short parsed (by omega) refused,
          length.1, finalStack, finalDest, finalMem, finalFrame, by change 9 ≤ 9; decide,
          by simp [guardTraceExpected, parsed, shallow, checked, inputs, fixed, List.append_assoc]⟩⟩
      · have ready : compared.rip = start.place.code + 70#64 := by
          rw [show compared.rip = _ from length.2.1, remain, limit, ite_eq_right low, lengthPc, BitVec.add_assoc]
          rfl
        have staysLength := (congrArg Regs.rax length.2.2.1).trans (fixedCheck.2.2.2.2.1.trans inputLength)
        have staysUsed := (congrArg Regs.rcx length.2.2.1).trans (fixedCheck.2.2.2.2.2.1.trans inputUsed)
        exact ⟨compared, _, ⟨guardTrace.append rest, .decode parsed
          ⟨ready, length.1, finalStack, finalDest, staysLength, staysUsed, by omega, finalMem, rfl⟩,
          length.1, finalStack, finalDest, finalMem, finalFrame, by change 9 ≤ 9; decide,
          by simp [guardTraceExpected, parsed, shallow, checked, inputs, fixed, List.append_assoc]⟩⟩

end Snappy.Uncompress.X86_64
