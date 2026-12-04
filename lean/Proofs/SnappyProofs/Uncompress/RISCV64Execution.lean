import SnappyProofs.Uncompress.RISCV64Schedule
import SnappyProofs.Uncompress.RISCV64Published
import SnappyProofs.Uncompress.ARM64Reference
import EthLib.Base.Proofs.ByteList

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

theorem referenceThrough (start : Invocation) :
    reference start = match SnappyReference.readLength start.place.bytes with
    | none => .error .corrupt
    | some (n, used) => if start.place.capacity < 24 + n then .error .bufferTooSmall
      else SnappyReference.uncompressBlock (start.place.bytes.drop used) n := by
  rw [reference, ← through_callees_matches_reference]
  unfold throughCallees
  rw [EthLib.Base.toList_eq_data_toList]
  simp only [SnappyReference.byteListHeaderSize]
  rfl

private theorem blockErrorNamed {input : List UInt8} {n : Nat} {error : SnappyReference.Refusal}
    (outcome : SnappyReference.uncompressBlock input n = .error error) : error = .corrupt := by
  unfold SnappyReference.uncompressBlock at outcome
  cases results : EthLib.Networking.Snappy.decompressElements n input ByteArray.empty input.length with
  | error failed => simp [results, bind, Except.bind, Except.mapError] at outcome; exact outcome.symm
  | ok bytes =>
    by_cases full : bytes.size = n
    · simp [results, bind, Except.bind, Except.mapError, full] at outcome
    · simp [results, bind, Except.bind, Except.mapError, full] at outcome; exact outcome.symm

def Response (start : Invocation) (after : Cursor start) : Prop :=
  match reference start with
  | .error code => after.cpu.reg 10#5 = BitVec.ofNat 64 code.status
  | .ok bytes => 24 + bytes.size ≤ start.place.capacity ∧ after.cpu.reg 10#5 = 0#64 ∧
    after.memory.read64 (start.place.output + 8#64) = 24#64 ∧
    after.memory.read64 (start.place.output + 16#64) = BitVec.ofNat 64 bytes.size ∧
    Block.RawOutput ⟨after.machine, after.cpu, after.memory⟩ (start.place.destination bytes.size).base bytes

def finished (start : Invocation) (cursor : Cursor start) : Invocation := {start with machine := cursor.machine}

structure Completed (start : Invocation) (after : Cursor start) (trace : List Event) : Prop where
  ran : Runs start (finished start after) trace.length trace
  bounded : trace.length ≤ Bound start
  grants : Within start.place trace
  temporal : OwnsEvents (BorrowedByte start.place) [] trace
  returns : Response start after
  capacity : after.memory.read64 start.place.output = start.memory.read64 start.place.output
  pc : after.cpu.pc = start.view.reg 1#5
  sp : after.cpu.reg 2#5 = start.view.reg 2#5
  saved : ∀ r : Reg, r ∈ preservedWords → after.cpu.reg r = start.view.reg r

private theorem complete {start : Invocation} (entry : Entry start) (current : Cursor start) {trace : List Event}
    (first : Path start.place.code trace start.machine current.machine) (grant : Within start.place trace)
    (owned : OwnsEvents (BorrowedByte start.place) [] trace)
    (bound : trace.length + 11 ≤ Bound start)
    (pc : current.cpu.pc = start.place.code + 118#64) (sp : current.cpu.reg 2#5 = start.place.stack.base)
    (frame : FrameSaved start current.memory) (response : Response start current)
    (capacityPreserved : current.memory.read64 start.place.output = start.memory.read64 start.place.output) :
    ∃ after : Cursor start, Completed start after (trace ++ returnTrace start.place) := by
  obtain ⟨after, tail, done, status, stack, kept, memory⟩ := finishReturn entry current pc sp frame
  have payload : Response start after := by
    unfold Response at response ⊢
    cases out : reference start with
    | error error => rw [out] at response; exact status.trans response
    | ok bytes =>
      rw [out] at response
      refine ⟨response.1, status.trans response.2.1, ?_, ?_, ?_⟩
      · rw [memory]; exact response.2.2.1
      · rw [memory]; exact response.2.2.2.1
      · intro i inside
        have atByte := response.2.2.2.2 i inside
        have capacity := response.1
        have writable : 24 + i < start.place.outputRegion.size := by
          change 24 + i < max start.place.capacity 8
          have := Nat.le_max_left start.place.capacity 8
          omega
        have address : Snappy.UncompressBlock.RISCV64.addressAt (start.place.destination bytes.size).base i =
            start.place.output + BitVec.ofNat 64 (24 + i) := by
          unfold Snappy.UncompressBlock.RISCV64.addressAt Placement.destination
          rw [BitVec.ofNat_add, BitVec.add_assoc]
        change current.machine.mem.get? (Snappy.UncompressBlock.RISCV64.addressAt (start.place.destination bytes.size).base i).toNat = _ at atByte
        change after.machine.mem.get? (Snappy.UncompressBlock.RISCV64.addressAt (start.place.destination bytes.size).base i).toNat = _
        rw [address] at atByte ⊢
        rw [current.ram _ (outMapped entry current writable)] at atByte
        rw [after.ram _ (outMapped entry after writable), memory]
        exact atByte
  refine ⟨after, ⟨rfl, rfl, after.registers.pc.trans (congrArg some done), first.append tail⟩, ?_, grant.append ((returnStaticWithin entry).grants entry),
    owned.append ((returnStaticWithin entry).owns entry), payload, memory.symm ▸ capacityPreserved, done, stack, kept⟩
  simpa [returnTrace] using bound

private theorem prefixBound (p : Placement) (parsed : Bool) :
    (beforeReaderTrace p).length + (guardTrace p parsed).length ≤ 27 := by
  unfold beforeReaderTrace setupTrace guardTrace guardFrontTrace capacityTrace
  cases parsed <;> cases decide (p.capacity < 24) <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_range] <;> decide

private theorem decoderBound {start : Invocation} (entry : Entry start) {ready : Cursor start} {n used : Nat}
    (fit : 24 + n ≤ start.place.capacity) (trace : List Event)
    (bound : trace.length ≤ Block.instructionBound (decoderInvocation ready n used)) :
    trace.length ≤ start.place.bytes.length * (7 * start.place.bytes.length + 7 * start.place.capacity + 44) + 11 := by
  unfold Snappy.UncompressBlock.RISCV64.instructionBound Snappy.UncompressBlock.RISCV64.perElementBound at bound
  change trace.length ≤ (start.place.input.size - used) * (7 * (start.place.input.size - used) + 7 * n + 44) + 11 at bound
  have amount := Nat.sub_le start.place.input.size used
  rw [← entry.inputSize] at bound amount
  exact Nat.le_trans bound (Nat.add_le_add_right (Nat.mul_le_mul amount (by omega)) 11)

set_option maxHeartbeats 2500000 in
theorem execute (reader : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract)
    (decoder : SnappyProofs.Equal Block.expected) {start : Invocation} (entry : Entry start) :
    ∃ after : Cursor start, Completed start after (publicSchedule start.place) := by
  obtain ⟨readerStart, prologue, readers, readerMemory⟩ := setupReplay entry
  obtain ⟨readerBack, steps, lengthTrace, lengthRun⟩ := runReader reader entry readerStart readers readerMemory
  have lengthSchedule : lengthTrace = readerSchedule start.place := lengthRun.observedTrace
  have reading := reader_path lengthRun.actual.2.2.2
  have lengthBound : lengthTrace.length ≤ 84 := by rw [lengthRun.actual.2.1]; exact lengthRun.bound
  obtain ⟨guard, checks, branch, sp, memory⟩ := runGuard entry lengthRun
  let head := (beforeReaderTrace start.place ++ lengthTrace) ++
    guardTrace start.place (SnappyReference.readLength start.place.bytes).isSome
  have beginning : Path start.place.code head start.machine guard.machine := (prologue.append reading).append checks
  have permitted : StaticWithin start.place head :=
    ((setupStaticWithin entry).append (readerStaticWithin entry lengthRun)).append (guardStaticWithin entry _)
  have lengthHead : head.length ≤ 111 := by
    have sum := prefixBound start.place (SnappyReference.readLength start.place.bytes).isSome
    simp only [head, List.length_append]
    omega
  have oldCapacity := originalCapacity entry
  have atGuard : guard.memory.read64 start.place.output = start.memory.read64 start.place.output := by
    rw [memory]; exact oldCapacity
  have headEq : head = sharedSchedule start.place := by
    dsimp only [head, sharedSchedule]
    rw [lengthSchedule]
  cases branch with
  | corrupt pc status parsed =>
    have response : Response start guard := by rw [Response, referenceThrough, parsed]; exact status
    obtain ⟨after, done⟩ := complete entry guard beginning (permitted.grants entry) (permitted.owns entry) (by unfold Bound; omega) pc sp
      (memory.symm ▸ resultFrameSaved start) response atGuard
    refine ⟨after, ?_⟩
    unfold publicSchedule sharedSchedule resultSchedule
    rw [parsed, List.append_nil]
    unfold sharedSchedule at headEq
    rw [parsed] at headEq
    exact headEq ▸ done
  | short n used pc parsed insufficient =>
    obtain ⟨refused, stopped, stoppedPC, status, stoppedSP, stoppedMemory⟩ := refuseCapacity entry guard pc
    have tail := Path.cons stopped (Path.empty _ _)
    have response : Response start refused := by
      rw [Response, referenceThrough, parsed]
      change (match (if start.place.capacity < 24 + n then Except.error SnappyReference.Refusal.bufferTooSmall
          else SnappyReference.uncompressBlock (start.place.bytes.drop used) n) with
        | Except.error code => refused.cpu.reg 10#5 = BitVec.ofNat 64 code.status
        | .ok bytes => _)
      rw [ite_eq_left insufficient]
      exact status
    obtain ⟨after, done⟩ := complete entry refused (beginning.append tail)
      ((permitted.append (noDataStaticWithin entry (by decide))).grants entry)
      ((permitted.append (noDataStaticWithin entry (by decide))).owns entry) (by
      unfold Bound
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega) stoppedPC (stoppedSP.trans sp) (stoppedMemory.symm ▸ memory.symm ▸ resultFrameSaved start) response
      (congrArg (fun m : Memory => m.read64 start.place.output) stoppedMemory |>.trans atGuard)
    refine ⟨after, ?_⟩
    unfold publicSchedule resultSchedule
    rw [parsed]
    simpa only [ite_eq_left insufficient, headEq] using done
  | ready n used pc parsed fit declared consumed output =>
    obtain ⟨ready, repack, decoderState⟩ :=
      setupDecoder entry guard pc sp parsed fit declared consumed output memory
    obtain ⟨child, decoderEvents, returned⟩ := runDecoder decoder entry ready decoderState
    have decoderEventsEq : decoderEvents = decoderSchedule start.place n used := returned.observedTrace
    have decodeSize := decoderBound entry fit decoderEvents returned.bound
    obtain ⟨decision, stopped, decisionPC, decisionRegs, decisionMemory⟩ := decodeStatus entry child returned.pc
    have reached := ((beginning.append repack).append returned.path).append (Path.cons stopped (Path.empty _ _))
    have decodeHead := permitted.append (packStaticWithin entry)
    have testOwned := noDataStaticWithin entry (offset := 98) (width := 2) (by decide)
    have childPermitted := ((decodeHead.grants entry).append
      (decoderWithin entry decoderState returned)).append (testOwned.grants entry)
    have childTemporal : OwnsEvents (BorrowedByte start.place) [] _ :=
      (((decodeHead.owns entry).append (decoderOwns entry decoderState returned _)).append (testOwned.owns entry))
    have decisionSP := (decisionRegs 2).trans returned.sp
    have decisionOut := (decisionRegs 9).trans returned.output
    cases decoded : SnappyReference.uncompressBlock (start.place.bytes.drop used) n with
    | error code =>
      have corrupt := blockErrorNamed decoded
      subst code
      have decoderStatus : child.cpu.reg 10#5 = 2#64 := by
        have status := returned.status
        change child.cpu.reg 10#5 = Snappy.UncompressBlock.RISCV64.statusValue
          (SnappyReference.uncompressBlock (start.place.bytes.drop used) n).toOption.isSome at status
        rw [decoded] at status
        exact status
      have finishPC : decision.cpu.pc = start.place.code + 118#64 := by rw [decisionPC, decoderStatus]; rfl
      have response : Response start decision := by
        rw [Response, referenceThrough, parsed]
        simp only [ite_eq_right (by omega : ¬start.place.capacity < 24 + n), decoded]
        exact (decisionRegs 10).trans decoderStatus
      obtain ⟨after, done⟩ := complete entry decision reached childPermitted childTemporal (by
        unfold Bound
        simp only [List.length_append, List.length_cons, List.length_nil, packSourceTrace, packOutputTrace]
        omega) finishPC decisionSP (decisionMemory.symm ▸ returned.frame) response
        (congrArg (fun m : Memory => m.read64 start.place.output) decisionMemory |>.trans returned.capacity)
      refine ⟨after, ?_⟩
      unfold publicSchedule resultSchedule
      rw [parsed]
      simp only [ite_eq_right (by omega : ¬start.place.capacity < 24 + n), decoded, Except.toOption,
        Option.isSome_none, Bool.false_eq_true, ite_false, List.append_nil, List.append_assoc]
      simpa only [headEq, decoderEventsEq, List.append_assoc] using done
    | ok bytes =>
      have decoderStatus : child.cpu.reg 10#5 = 0#64 := by
        have status := returned.status
        change child.cpu.reg 10#5 = Snappy.UncompressBlock.RISCV64.statusValue
          (SnappyReference.uncompressBlock (start.place.bytes.drop used) n).toOption.isSome at status
        rw [decoded] at status
        exact status
      have publicationPC : decision.cpu.pc = start.place.code + 100#64 := by rw [decisionPC, decoderStatus]; rfl
      obtain ⟨published, writes, tailPC, status, stack, publishedMem⟩ :=
        publishOutput entry decision n publicationPC decisionSP decisionOut
          (decisionMemory.symm ▸ returned.declared) (by omega)
      have pub : published.memory = publishedMemory start.place child.memory n := publishedMem.trans
        (congrArg (fun m => publishedMemory start.place m n) decisionMemory)
      have frame := publicationFrame entry fit returned.frame
      have hasBytes : (Block.modeledReference (decoderInvocation ready n used)).toOption = some bytes := by
        change (SnappyReference.uncompressBlock (start.place.bytes.drop used) n).toOption = _
        rw [decoded]
        rfl
      obtain ⟨size, inputBytes⟩ := returned.bytes bytes hasBytes
      have payload := publishedBytes entry child published fit pub size inputBytes
      have words := publicationWords start.place child.memory n
      have response : Response start published := by
        rw [Response, referenceThrough, parsed]
        simp only [ite_eq_right (by omega : ¬start.place.capacity < 24 + n), decoded]
        refine ⟨by omega, status, ?_, ?_, ?_⟩
        · rw [pub]; exact words.1
        · rw [pub, size]; exact words.2
        · rwa [size]
      obtain ⟨after, done⟩ := complete entry published (reached.append writes)
        (childPermitted.append ((publishStaticWithin entry (by omega)).grants entry))
        (childTemporal.append ((publishStaticWithin entry (by omega)).owns entry)) (by
        unfold Bound
        simp only [List.length_append, List.length_cons, List.length_nil, packSourceTrace, packOutputTrace, publishTrace]
        omega) tailPC stack (pub.symm ▸ frame) response
        ((congrArg (fun m : Memory => m.read64 start.place.output) pub).trans
          ((publishedCapacity start.place child.memory n).trans returned.capacity))
      refine ⟨after, ?_⟩
      unfold publicSchedule resultSchedule
      rw [parsed]
      simp only [ite_eq_right (by omega : ¬start.place.capacity < 24 + n), decoded, Except.toOption,
        Option.isSome_some, ite_true, List.append_assoc]
      simpa only [headEq, decoderEventsEq, List.append_assoc] using done

end Snappy.Uncompress.RISCV64
