import SnappyProofs.GetUncompressedLength.X86_64ReplayPrefix
import SnappyProofs.GetUncompressedLength.X86_64ReplayTail
import SnappyProofs.ReadLength.PublicPreamble

namespace Snappy.GetUncompressedLength.X86_64

open X86 SnappyProofs
open Snappy.ReadLength.X86_64 (Access CallState callRuns callABI callReference callFootprint
  containsOffset distinctAddresses frameView readAfterStore)

theorem resultStatus {start : Invocation} {mid : CallState}
    (result : callReference (readerStart start) mid) :
    (mid.cpu.regs.rax == 0#64) = (SnappyReference.readLength start.place.bytes).isSome := by
  cases found : SnappyReference.readLength start.place.bytes with
  | none =>
    simp only [callReference, readerStart, found] at result
    rw [result.1]
    decide
  | some pair =>
    obtain ⟨n, used⟩ := pair
    simp only [callReference, readerStart, found] at result
    rw [result.1]
    rfl

theorem memoryOutsideStackAndOutput {start : Invocation} {mid : CallState} (entry : Entry start)
    (result : callReference (readerStart start) mid) (abi : callABI (readerStart start) mid)
    (running : mid.cpu.ms = none) {address : Val}
    (outsideStack : ¬start.place.stack.contains address 1) (outsideOutput : ¬start.place.output.contains address 1) :
    (finishInvocation start mid).cpu.mem.read address = start.cpu.mem.read address := by
  obtain ⟨branch, returnTarget, savedSlot, returnSlot⟩ := resultArguments entry result abi
  have execution := continuation mid.cpu running branch returnTarget savedSlot returnSlot
  dsimp only at execution
  obtain ⟨_, _, _, _, _, _, _, _, _, _, memory⟩ := execution
  change (afterReadLength mid.cpu).mem.read address = _
  rw [memory]
  have outside := storedOutside entry (returnedWriteBounds start) start.cpu.mem outsideStack
  split
  · rw [(readerKeepsAddresses entry abi).2.1, readerMemory entry result]
    simp only [Mem.writeSize, Size.bytes]
    rw [readAfterStore]
    · exact outside
    · intro i within overlap
      change i < 8 at within
      have valid := entry.valid start.place.output (by simp)
      have inside := containsOffset valid (offset := i) (width := 1)
        (by have extent := entry.outputSize; omega) (by decide)
      exact outsideOutput (overlap.symm ▸ inside)
  · rw [readerMemory entry result]
    exact outside

theorem postReference {start : Invocation} {mid : CallState} (entry : Entry start)
    (result : callReference (readerStart start) mid) (abi : callABI (readerStart start) mid)
    (running : mid.cpu.ms = none) : ReferencePost start (finishInvocation start mid) := by
  obtain ⟨branch, returnTarget, savedSlot, returnSlot⟩ := resultArguments entry result abi
  let source : ByteArray := ⟨start.place.bytes.toArray⟩
  have outcome := continuation_reference source mid.cpu (readerValue entry result abi) running
    branch returnTarget savedSlot returnSlot
  dsimp only at outcome
  unfold ReferencePost
  change (match SnappyReference.getUncompressedLength source with
    | .ok n => (afterReadLength mid.cpu).regs.rax = 0#64 ∧
        (afterReadLength mid.cpu).mem.readSize .q start.place.output.base = BitVec.ofNat 64 n
    | .error _ => (afterReadLength mid.cpu).regs.rax = 2#64 ∧
        ∀ address, start.place.output.contains address 1 →
          (afterReadLength mid.cpu).mem.read address = start.cpu.mem.read address)
  cases spec : SnappyReference.getUncompressedLength source with
  | error err =>
    rw [spec] at outcome
    refine ⟨outcome.1, ?_⟩
    intro address inOutput
    rw [outcome.2, readerMemory entry result]
    apply storedOutside entry (returnedWriteBounds start)
    intro inStack
    exact distinctAddresses (entry.stackSeparate start.place.output (by simp)) inStack inOutput
  | ok n =>
    rw [spec] at outcome
    refine ⟨outcome.1, ?_⟩
    rw [outcome.2, (readerKeepsAddresses entry abi).2.1]
    exact readSize_writeSize_q _ _ _

theorem referenceView (start finish : Invocation) :
    ReferencePost start finish ↔
      match (SnappyReference.readLength start.place.bytes).map Prod.fst with
      | none => finish.cpu.regs.rax = 2#64 ∧
          ∀ address, start.place.output.contains address 1 → finish.cpu.mem.read address = start.cpu.mem.read address
      | some n => finish.cpu.regs.rax = 0#64 ∧ finish.cpu.mem.readSize .q start.place.output.base = BitVec.ofNat 64 n := by
  let source : ByteArray := ⟨start.place.bytes.toArray⟩
  have bridge : (SnappyReference.getUncompressedLength source).toOption =
      (SnappyReference.readLength start.place.bytes).map Prod.fst := by
    simpa [source, EthLib.Base.toList_eq_data_toList] using (Snappy.GetUncompressedLength.reference_length source)
  rw [← bridge]
  unfold ReferencePost
  cases SnappyReference.getUncompressedLength source <;> rfl

theorem exitFields {start : Invocation} {mid : CallState} (entry : Entry start)
    (result : callReference (readerStart start) mid) (abi : callABI (readerStart start) mid)
    (running : mid.cpu.ms = none) :
    (finishInvocation start mid).cpu.rip = returnAddress start ∧ (finishInvocation start mid).cpu.ms = none ∧
    (finishInvocation start mid).cpu.regs.rsp = start.cpu.regs.rsp + 8#64 ∧
    (finishInvocation start mid).cpu.regs.rbx = start.cpu.regs.rbx := by
  obtain ⟨branch, returnTarget, savedSlot, returnSlot⟩ := resultArguments entry result abi
  obtain ⟨sp, _, _⟩ := readerKeepsAddresses entry abi
  have machine := continuation mid.cpu running branch returnTarget savedSlot returnSlot
  dsimp only at machine
  obtain ⟨pc, live, _, rsp, rbx, _, _, _, _, _, _⟩ := machine
  rw [sp, stackAt_add start.place 8 40, returnWord entry result] at pc
  rw [sp, stackAt_add start.place 8 32, savedWord entry result] at rbx
  rw [sp, stackAt_add start.place 8 48] at rsp
  refine ⟨pc, live, ?_, rbx⟩
  rw [entry.stackArg, stackAt_add start.place 48 8]
  exact rsp

def totalTrace (start : Invocation) (readerTrace : List (List Access)) : List (List Access) :=
  (List.range' 0 11).map (prefixEvents start.place) ++ readerTrace ++
    exitEvents start.place (SnappyReference.readLength start.place.bytes).isSome

structure Completion (start : Invocation) (mid : CallState) (steps : Nat) (readerTrace : List (List Access)) : Prop where
  callee : callRuns (readerStart start) mid steps readerTrace
  bound : steps ≤ 89
  reference : callReference (readerStart start) mid
  footprint : callFootprint (readerStart start) mid readerTrace
  abi : callABI (readerStart start) mid
  frame : sameMachineFrame mid.cpu (finishInvocation start mid).cpu
  whole : Runs start (finishInvocation start mid) (totalTrace start readerTrace).length (totalTrace start readerTrace)

theorem complete (verified : Equal Snappy.ReadLength.X86_64.contract) {start : Invocation} (entry : Entry start) :
    ∃ mid steps readerTrace, Completion start mid steps readerTrace := by
  have ready := entryForReader entry
  obtain ⟨mid, steps, trace, finished⟩ := verified.terminates (readerStart start) ready
  obtain ⟨bound, ref, footprint, abi, _⟩ := verified.correct ready finished
  have linked := linkReaderPath (entry.valid start.place.wrapperCode (by simp))
    (entry.valid start.place.readerCode (by simp)) entry.codeSeparate finished.2.2.2.2.2
  obtain ⟨tail, frame⟩ := tailReplay entry finished.2.2.2.1 ref abi
  rw [resultStatus ref] at tail
  have fields := exitFields entry ref abi finished.2.2.2.1
  refine ⟨mid, steps, trace, finished, bound, ref, footprint, abi, frame, rfl, rfl, rfl, fields.1, fields.2.1, ?_⟩
  exact ((prefixReplay entry).append linked).append tail

theorem completionUnique {start final : Invocation} {mid : CallState} {steps leafSteps : Nat}
    {trace leafTrace : List (List Access)} (entry : Entry start) (actual : Runs start final steps trace)
    (known : Completion start mid leafSteps leafTrace) :
    final = finishInvocation start mid ∧ trace = totalTrace start leafTrace ∧ steps = (totalTrace start leafTrace).length := by
  have outer := entry.valid start.place.wrapperCode (by simp)
  have inner := entry.valid start.place.readerCode (by simp)
  have stopped {s : Invocation} (pc : s.cpu.rip = returnAddress start) :
      linkedFetch start.place.code start.place.readerCode.base s.cpu = none := by
    apply linkedFetch_outside outer inner
    · rw [pc]; exact entry.returnOutside.1
    · rw [pc]; exact entry.returnOutside.2
  obtain ⟨machine, events⟩ := actual.2.2.2.2.2.unique known.whole.2.2.2.2.2
    (stopped actual.2.2.2.1) (stopped known.whole.2.2.2.1)
  refine ⟨?_, events, actual.2.2.1.symm.trans (congrArg List.length events)⟩
  rcases final with ⟨place, grants, cpu⟩
  obtain ⟨samePlace, sameGrants, _⟩ := actual
  cases samePlace
  cases sameGrants
  cases machine
  rfl

theorem totalLength {start : Invocation} {mid : CallState} {steps : Nat} {trace : List (List Access)}
    (known : Completion start mid steps trace) : (totalTrace start trace).length ≤ 107 := by
  have count := known.callee.2.2.1
  have ceiling := known.bound
  unfold totalTrace
  simp only [List.length_append, List.length_map, List.length_range']
  cases (SnappyReference.readLength start.place.bytes).isSome <;> simp [exitEvents] <;> omega

theorem publicReference {a b : Invocation} (same : PublicEq a b) :
    SnappyReference.readLength a.place.bytes = SnappyReference.readLength b.place.bytes := by
  have headerBytes := same.2.2.2.2.2.2.1
  rw [← Snappy.ReadLength.reference_take_five a.place.bytes,
    ← Snappy.ReadLength.reference_take_five b.place.bytes, headerBytes]

theorem publicForReader {a b : Invocation} (left : Entry a) (right : Entry b) (same : PublicEq a b) :
    Snappy.ReadLength.X86_64.publicEq (readerStart a) (readerStart b) := by
  obtain ⟨code, _, payload, _, stack, count, preamble, _⟩ := same
  refine ⟨?_, ?_, payload, ?_, ?_, count, preamble, ?_⟩
  · simp [readerStart, Placement.readerCode, code]
  · simp [readerStart, Placement.stackAt, stack]
  · simp [readerStart, Placement.stackAt, stack]
  · simp [readerStart, stack]
  · change (readerStart a).cpu.mem.readSize .q a.place.stack.base =
      (readerStart b).cpu.mem.readSize .q b.place.stack.base
    rw [(setupLocals left).2.2, (setupLocals right).2.2, code]

theorem totalTracePublic {a b : Invocation} {traceA traceB : List (List Access)}
    (same : PublicEq a b) (reader : traceA = traceB) : totalTrace a traceA = totalTrace b traceB := by
  have result := publicReference same
  obtain ⟨code, header, _, output, stack, _, _, _⟩ := same
  rw [totalTrace, totalTrace, reader, result]
  have entryEvents : (List.range' 0 11).map (prefixEvents a.place) = (List.range' 0 11).map (prefixEvents b.place) := by
    apply List.map_congr_left
    intro n _
    unfold prefixEvents
    rw [code]
    split <;> simp [Placement.stackAt, header, stack]
  have tail : exitEvents a.place (SnappyReference.readLength b.place.bytes).isSome =
      exitEvents b.place (SnappyReference.readLength b.place.bytes).isSome := by
    simp [exitEvents, Snappy.ReadLength.X86_64.fetchEvent, Placement.stackAt, code, output, stack]
  rw [entryEvents, tail]

end Snappy.GetUncompressedLength.X86_64
