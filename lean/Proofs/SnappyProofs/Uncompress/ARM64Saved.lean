import SnappyProofs.Uncompress.ARM64BlockGrants
import SnappyProofs.Uncompress.ARM64Epilogue

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (epilogue epilogue_stack epilogue_link epilogue_registers
  prelude_saved stackBase StackSaved stackRegisters storeStack)
open SnappyProofs.ARM64Memory

theorem reader_stack_saved (s : Invocation) :
    StackSaved s.cpu (readerStart s).cpu.mem := by
  let ready := Snappy.GetUncompressedLength.ARM64.prelude s.cpu
  let addr := ready.readReg64 .x0
  let payload := addr + ready.mem.read64 (addr + 8#64)
  let count := ready.mem.read64 (addr + 16#64)
  have stack : ready.sp = stackBase s.cpu := (Snappy.GetUncompressedLength.ARM64.prelude_placement _).1
  change StackSaved s.cpu ((ready.mem.write64 (ready.sp + 96#64) payload).write64 (ready.sp + 104#64) count)
  rw [stack]
  exact ((prelude_saved s.cpu).writeLocal 96 (by decide) (by decide) (by decide) payload).writeLocal 104
    (by decide) (by decide) (by decide) count

theorem after_reader_saved {s : Invocation} {finish : ReaderState}
    (reference : Snappy.ReadLength.ARM64.callReference (readerStart s) finish) :
    StackSaved s.cpu finish.cpu.mem := by
  cases answer : readerAnswer s with
  | none =>
    have parsed : SnappyReference.readLength s.bytes.toList = none := answer
    have result : finish.cpu.readReg64 .x0 = 2 ∧ finish.cpu.mem = (readerStart s).cpu.mem := by
      simpa only [Snappy.ReadLength.ARM64.callReference, readerStart, readerPlacement, parsed] using reference
    rw [result.2]
    exact reader_stack_saved s
  | some v =>
    obtain ⟨n, used⟩ := v
    have parsed : SnappyReference.readLength s.bytes.toList = some (n, used) := answer
    let initial := (readerStart s).cpu.mem
    let frame := stackBase s.cpu
    let low := initial.write64 (frame + 112#64) (BitVec.ofNat 64 n)
    have result : finish.cpu.readReg64 .x0 = 0 ∧
        finish.cpu.mem = low.write64 (frame + 112#64 + 8#64) (BitVec.ofNat 64 used) := by
      simpa only [initial, frame, low, Snappy.ReadLength.ARM64.callReference, readerStart, readerPlacement,
        readerResult, frameRegion, parsed] using reference
    rw [result.2, BitVec.add_assoc frame 112#64, show 112#64 + 8#64 = 120#64 by rfl]
    exact ((reader_stack_saved s).writeLocal 112 (by decide) (by decide) (by decide) _).writeLocal 120
      (by decide) (by decide) (by decide) _

theorem decoder_stack_saved {s : Invocation} {state : State} {declared used : Nat}
    (ready : DecodeReady s state declared used) (before : StackSaved s.cpu state.mem) :
    StackSaved s.cpu (calledBlock s.cpu.pc state).mem := by
  rw [calledBlock_mem, ready.stack]
  change StackSaved s.cpu (storeStack (stackBase s.cpu) state.mem (decoderStores state))
  have a := before.writeLocal 96 (by decide) (by decide) (by decide) (blockBaseWord state)
  have b := a.writeLocal 104 (by decide) (by decide) (by decide) (blockCountWord state)
  have c := b.writeLocal 112 (by decide) (by decide) (by decide) (state.readReg64 .x19 + 24#64)
  exact c.writeLocal 120 (by decide) (by decide) (by decide) (state.readReg64 (.gpr 4))

structure FinalABI (init : Invocation) (endState : State) : Prop where
  pc : endState.pc = init.cpu.readReg64 .lr
  sp : endState.sp = init.cpu.sp
  saved : ∀ i : Fin stackRegisters.length, endState.readReg64 stackRegisters[i] =
    init.cpu.readReg64 stackRegisters[i]

theorem restore_saved {s : Invocation} {state : State}
    (frame : state.sp = (frameRegion s).base) (saved : StackSaved s.cpu state.mem) :
    FinalABI s (epilogue state) :=
  ⟨epilogue_link frame saved, epilogue_stack frame, epilogue_registers frame saved⟩

end Snappy.Uncompress.ARM64
