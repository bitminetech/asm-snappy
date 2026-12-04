import SnappyProofs.Uncompress.RISCV64DecoderEntry
import SnappyProofs.UncompressBlock.RISCV64Expected
import SnappyProofs.UncompressBlock.RISCV64Execution

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Event containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion)

namespace Block
export Snappy.UncompressBlock.RISCV64
  (ByteView Done Footprint RawOutput PreservedRegister callRuns expected executes instructionBound modeledReference publicSchedule)
end Block

structure DecoderReturned (start : Invocation) (ready after : Cursor start) (n used : Nat)
    (trace : List Event) : Prop where
  checked : Block.callRuns (decoderInvocation ready n used)
    ⟨(decoderInvocation ready n used).place, ⟨after.machine, after.cpu, after.memory⟩⟩ trace.length trace
  bound : trace.length ≤ Block.instructionBound (decoderInvocation ready n used)
  observedTrace : trace = Block.publicSchedule (decoderInvocation ready n used).place
  path : Path start.place.code trace ready.machine after.machine
  accesses : Block.Footprint (decoderInvocation ready n used) trace
  pc : after.cpu.pc = start.place.code + 98#64
  sp : after.cpu.reg 2#5 = start.place.stack.base
  output : after.cpu.reg 9#5 = start.place.output
  frame : FrameSaved start after.memory
  capacity : after.memory.read64 start.place.output = start.memory.read64 start.place.output
  declared : after.memory.read64 (start.place.stackAt 104) = BitVec.ofNat 64 n
  status : after.cpu.reg 10#5 = Snappy.UncompressBlock.RISCV64.statusValue
    (Block.modeledReference (decoderInvocation ready n used)).toOption.isSome
  bytes : ∀ result, (Block.modeledReference (decoderInvocation ready n used)).toOption = some result →
    result.size = n ∧ Block.RawOutput ⟨after.machine, after.cpu, after.memory⟩ (start.place.destination n).base result
  usedOnly : ∀ a, ¬(start.place.destination n).contains a 1 →
    after.machine.mem.get? a.toNat = ready.machine.mem.get? a.toNat
  cellsOnly : ∀ a, ¬(start.place.destination n).contains a 1 →
    after.memory.cells a = ready.memory.cells a
  silent : after.machine.sailOutput = ready.machine.sailOutput

theorem runDecoder (verified : SnappyProofs.Equal Block.expected)
    {start : Invocation} (entry : Entry start) {n used : Nat} (ready : Cursor start)
    (state : DecodeReady start ready n used) :
    ∃ after : Cursor start, ∃ trace, DecoderReturned start ready after n used trace := by
  let call := decoderInvocation ready n used
  let checked := prepareDecoder entry ready state
  obtain ⟨canonical, events, count, schedule, scopeWitness, done⟩ := Block.executes checked
  obtain ⟨final, steps, trace, actual⟩ := verified.terminates call checked
  obtain ⟨bound, reference, footprint, _, effects⟩ := verified.correct checked actual
  have unique := Snappy.UncompressBlock.RISCV64.Path.completed_unique checked done.live.registers actual.2.1
    done.returnPC actual.2.2.2.2.1 scopeWitness.1 actual.2.2.2.1
  have dest := destinationContained entry state.fit
  let after : Cursor start :=
    { machine := canonical.machine
      cpu := canonical.registers
      memory := canonical.memory
      registers := done.live.registers
      ram := done.live.ram
      system := ready.system.trans done.live.system
      permissions := decoderPermissions ready canonical.memory done.live.permissions
      cells := by
        intro address outside
        exact (done.live.cells address (fun overlap => outside (.inr (containsSubregion dest overlap)))).trans
          (ready.cells address outside)
      abi := by
        intro r saved
        have decoderKeeps : Block.PreservedRegister r := by
          rcases saved with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (done.abi r decoderKeeps).trans (ready.abi r saved)
      raw := by
        intro address outside
        exact (done.live.raw address (fun overlap => outside (.inr (containsSubregion dest overlap)))).trans
          (ready.raw address outside) }
  have preservesFrame : FrameSaved start after.memory := by
    intro i small
    rw [← state.frame i small]
    apply read64_eq_of_cells
    intro j within
    rw [stackAt_add]
    apply done.live.cells
    intro reaches
    have savedByte := stackWithin entry (offset := 8 * i + j) (width := 1) (by omega) (by decide)
    exact separatedPoint (entry.stackSeparate start.place.outputRegion (by simp)) savedByte
      (containsSubregion dest reaches)
  have declared : after.memory.read64 (start.place.stackAt 104) = BitVec.ofNat 64 n := by
    rw [← state.outputCount]
    apply read64_eq_of_cells
    intro j within
    rw [stackAt_add]
    apply done.live.cells
    intro reaches
    have savedByte := stackWithin entry (offset := 104 + j) (width := 1) (by omega) (by decide)
    exact separatedPoint (entry.stackSeparate start.place.outputRegion (by simp)) savedByte
      (containsSubregion dest reaches)
  have capacity : after.memory.read64 start.place.output = start.memory.read64 start.place.output := by
    rw [← state.capacity]
    apply read64_eq_of_cells
    intro i small
    exact done.live.cells _ (outsideDestination entry state.fit small)
  refine ⟨after, events, ?_⟩
  constructor
  · exact ⟨rfl, after.registers, after.ram, scopeWitness.1, done.returnPC, rfl⟩
  · exact count
  · exact schedule
  · exact decoder_path scopeWitness.1
  · exact unique.2.symm ▸ footprint
  · exact done.returnPC.trans state.link
  · exact (done.abi 2 (by decide)).trans state.sp
  · exact (done.abi 9 (by decide)).trans state.output
  · exact preservesFrame
  · exact capacity
  · exact declared
  · exact done.status
  · intro result success
    have claims := reference.2 result success
    refine ⟨claims.1, ?_⟩
    intro index small
    change canonical.machine.mem.get? _ = _
    rw [unique.1]
    exact claims.2 index small
  · exact done.live.raw
  · exact done.live.cells
  · exact scopeWitness.2.2

end Snappy.Uncompress.RISCV64
