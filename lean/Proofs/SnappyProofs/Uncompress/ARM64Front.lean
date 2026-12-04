import SnappyProofs.Uncompress.ARM64ReaderReturn
import SnappyProofs.Uncompress.ARM64Publish

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (stackBase StackReadable)

def readerAnswer (s : Invocation) : Option (Nat × Nat) := SnappyReference.readLength s.bytes.toList

def afterReader (base : Addr) (s : State) : State :=
  s.setPC (if s.readReg64 .x0 = 0#64 then base + 64#64 else restoreEntry base)

def checksStart (base : Addr) (s : State) : State :=
  readCapacity (readLocalLength (afterReader base s))

def fixedCheck (base : Addr) (s : State) : State := fixedResult base (checksStart base s)
def lengthCheck (base : Addr) (s : State) : State := lengthResult base (fixedCheck base s)

structure ReadTransition (initial : Invocation) (finish : ReaderState) (steps : Nat)
    (wrapper : List Access) (trace : List ReaderEvent) : Prop where
  prologue : WrapperSteps initial.cpu.pc 15 wrapper initial.cpu (readerStart initial).cpu
  wrapperShape : wrapper = nominalTrace initial.cpu.pc (callerAddresses initial)
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  executed : Snappy.ReadLength.ARM64.callRuns (readerStart initial) finish steps trace
  bounded : steps ≤ 82
  reference : Snappy.ReadLength.ARM64.callReference (readerStart initial) finish
  footprint : Snappy.ReadLength.ARM64.callFootprint (readerStart initial) finish trace
  abi : Snappy.ReadLength.ARM64.callABI (readerStart initial) finish
  effects : Snappy.ReadLength.ARM64.callEffects (readerStart initial) finish

theorem start_with_reader (verified : CalleeProofs) {initial : Invocation} (entry : Entry initial) :
    ∃ finish steps wrapper trace, ReadTransition initial finish steps wrapper trace := by
  obtain ⟨execution, _⟩ := reaches_reader_shape entry
  obtain ⟨finish, steps, trace, _, reads, bounded, reference, footprint, abi, effects⟩ :=
    invoke_reader verified (base := initial.cpu.pc) (reader_entry entry)
  exact ⟨finish, steps, _, trace, execution, rfl, reads, bounded, reference, footprint, abi, effects⟩

private theorem no_preamble_status {s : Invocation} {finish : ReaderState}
    (missing : readerAnswer s = none)
    (reference : Snappy.ReadLength.ARM64.callReference (readerStart s) finish) :
    finish.cpu.readReg64 .x0 = 2#64 := by
  change SnappyReference.readLength s.bytes.toList = none at missing
  have result : finish.cpu.readReg64 .x0 = 2 ∧ finish.cpu.mem = (readerStart s).cpu.mem := by
    simpa only [Snappy.ReadLength.ARM64.callReference, readerStart, readerPlacement, missing] using reference
  exact result.1

theorem bad_header {s : Invocation} {finish : ReaderState} {steps : Nat} {wrapper : List Access}
    {reader : List ReaderEvent} (entry : Entry s) (transition : ReadTransition s finish steps wrapper reader)
    (missing : readerAnswer s = none) :
    let final := afterReader s.cpu.pc finish.cpu
    Shaped s.cpu.pc (callerAddresses s) [15] finish.cpu final ∧
      final.pc = restoreEntry s.cpu.pc ∧ final.readReg64 .x0 = 2#64 ∧
      Loaded s.cpu.pc final.mem ∧ CellsWithin (frameRegion s) s.cpu.mem final.mem := by
  let base := s.cpu.pc
  have status := no_preamble_status missing transition.reference
  have image := reader_after_image entry transition.reference
  have dispatch := reader_dispatch_shape (view := callerAddresses s) image transition.executed.2.2.1
    (returned_pc transition.abi)
  refine ⟨dispatch, ?_, status, image, reader_result_changes transition.reference⟩
  simp [afterReader, status, State.setPC]

theorem reads_capacity {s : Invocation} {finish : ReaderState} {steps : Nat} {wrapper : List Access}
    {reader : List ReaderEvent} {declared used : Nat} (entry : Entry s)
    (transition : ReadTransition s finish steps wrapper reader)
    (parsed : readerAnswer s = some (declared, used)) :
    let ready := checksStart s.cpu.pc finish.cpu
    Shaped s.cpu.pc (callerAddresses s) [15, 16, 17] finish.cpu ready ∧
      ready.pc = s.cpu.pc + 72#64 ∧ ready.status = .Running ∧
      ready.sp = (frameRegion s).base ∧
      ready.readReg64 (.gpr 4) = BitVec.ofNat 64 declared ∧
      ready.readReg64 (.gpr 5) = BitVec.ofNat 64 used ∧
      (ready.readReg64 (.gpr 6)).toNat = s.capacity ∧
      ready.readReg64 .x19 = s.outputBase ∧ ready.mem = finish.cpu.mem ∧
      Loaded s.cpu.pc ready.mem := by
  have image := reader_after_image entry transition.reference
  have framed := reader_result_changes transition.reference
  have sp := returned_stack transition.abi
  have out := returned_output entry transition.abi
  have running := transition.executed.2.2.1
  obtain ⟨status, declaredWord, usedWord⟩ := reader_length_values parsed transition.reference
  have dispatch := reader_dispatch_shape (view := callerAddresses s) image running (returned_pc transition.abi)
  let checked := afterReader s.cpu.pc finish.cpu
  have arrive : checked.pc = s.cpu.pc + 64#64 := by
    simp [checked, afterReader, status, State.setPC]
  have aligned : checked.spAligned = true := by
    change finish.cpu.spAligned = true
    rw [State.spAligned, sp]
    have frame : (frameRegion s).base &&& 15#64 = 0#64 := initial_frame_aligned entry
    simp [frame]
  have low : checked.mem.canRead (checked.sp + 112#64) 8 = true := by
    change finish.cpu.mem.canRead (finish.cpu.sp + 112#64) 8 = true
    rw [sp]
    exact framed.readable _ _ (entry.frameRead 112 (by decide))
  have high : checked.mem.canRead (checked.sp + 112#64 + 8#64) 8 = true := by
    change finish.cpu.mem.canRead (finish.cpu.sp + 112#64 + 8#64) 8 = true
    rw [sp, BitVec.add_assoc, show 112#64 + 8#64 = 120#64 by rfl]
    exact framed.readable _ _ (entry.frameRead 120 (by decide))
  have cap : checked.mem.canRead (checked.readReg64 .x19) 8 = true := by
    change finish.cpu.mem.canRead (finish.cpu.readReg64 .x19) 8 = true
    rw [out]
    exact framed.readable _ _ entry.outputCapacityPermission
  have loads := read_capacity_shape (s := checked) (view := callerAddresses s) image running arrive aligned low high cap sp out
  have capUnchanged : finish.cpu.mem.read64 s.outputBase = s.cpu.mem.read64 s.outputBase := by
    have unchanged := framed.outside_word (other := outputRegion s) (offset := 0)
      (entry.valid _ (by simp)) (entry.valid _ (by simp)) (entry.stackSeparate _ (by simp))
      (by exact entry.physicalOutputAtLeastWord)
    simpa [outputRegion] using unchanged
  let ready := checksStart s.cpu.pc finish.cpu
  have pc : ready.pc = s.cpu.pc + 72#64 := by
    change (readCapacity (readLocalLength checked)).pc = _
    simp [readCapacity, readLocalLength, Snappy.GetUncompressedLength.ARM64.pullPair,
      State.advancePC, State.writeReg64, arrive, BitVec.add_assoc]
  have declaredEq : ready.readReg64 (.gpr 4) = BitVec.ofNat 64 declared := by
    change finish.cpu.mem.read64 (finish.cpu.sp + 112#64) = _
    rw [sp]
    exact declaredWord
  have usedEq : ready.readReg64 (.gpr 5) = BitVec.ofNat 64 used := by
    change finish.cpu.mem.read64 (finish.cpu.sp + 112#64 + 8#64) = _
    rw [sp, BitVec.add_assoc, show 112#64 + 8#64 = 120#64 by rfl]
    exact usedWord
  have capacityEq : (ready.readReg64 (.gpr 6)).toNat = s.capacity := by
    change (finish.cpu.mem.read64 (finish.cpu.readReg64 .x19)).toNat = _
    rw [out, capUnchanged]
    exact entry.capacityWord
  exact ⟨dispatch.append loads, pc, running, sp, declaredEq, usedEq, capacityEq, out, rfl, image⟩

end Snappy.Uncompress.ARM64
