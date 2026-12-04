import SnappyProofs.Uncompress.RISCV64Invoke
import SnappyProofs.ReadLength.RISCV64ContractSafety

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (CallState Event callRuns callReference callFootprint callABI invocationFetched
  referenceMemory callerOutside)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree containsSubregion)

def readerResultMemory (start : Invocation) : Memory :=
  match SnappyReference.readLength start.place.bytes with
  | none => beforeReaderMemory start
  | some (n, used) => ((beforeReaderMemory start).write64 (start.place.stackAt 96) (BitVec.ofNat 64 n)).write64
      (start.place.stackAt 104) (BitVec.ofNat 64 used)

def readerStatus (start : Invocation) : Addr :=
  if (SnappyReference.readLength start.place.bytes).isSome then 0#64 else 2#64

theorem localWriteCells {start : Invocation} (entry : Entry start) (memory : Memory) {offset : Nat}
    (width : offset + 8 ≤ 112) (value : Addr) {address : Addr} (outside : ¬start.place.stack.contains address 1) :
    (memory.write64 (start.place.stackAt offset) value).cells address = memory.cells address := by
  apply write64_cells_outside
  intro i small bad
  have inside := stackWithin entry (offset := offset + i) (width := 1) (by omega) (by decide)
  rw [← stackAt_add] at inside
  exact outside (bad.symm ▸ inside)

private theorem frameMemoryOutside {start : Invocation} (entry : Entry start) {count : Nat} (bound : count ≤ 9)
    {address : Addr} (outside : ¬start.place.stack.contains address 1) :
    (frameMemory start count).cells address = start.memory.cells address := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [frameMemory_next, localWriteCells entry _ (by omega) _ outside]
    exact ih (by omega)

theorem beforeReaderMemoryOutside {start : Invocation} (entry : Entry start)
    {address : Addr} (outside : ¬start.place.stack.contains address 1) :
    (beforeReaderMemory start).cells address = start.memory.cells address := by
  unfold beforeReaderMemory localSpanMemory
  rw [localWriteCells entry _ (by decide) _ outside, localWriteCells entry _ (by decide) _ outside]
  exact frameMemoryOutside entry (by decide) outside

theorem resultCells {start : Invocation} (entry : Entry start) {address : Addr} (outside : ¬start.place.stack.contains address 1) :
    (readerResultMemory start).cells address = (beforeReaderMemory start).cells address := by
  unfold readerResultMemory
  split
  · rfl
  · rw [localWriteCells entry _ (by decide) _ outside, localWriteCells entry _ (by decide) _ outside]

theorem resultPermissions (start : Invocation) {cursor : Cursor start} (memory : cursor.memory = beforeReaderMemory start) :
    PermissionsAgree start.memory (readerResultMemory start) := by
  have permissions := cursor.permissions
  rw [memory] at permissions
  unfold readerResultMemory
  split
  · exact permissions
  · exact (permissions.write64 _ _).write64 _ _

theorem resultFrameSaved (start : Invocation) : FrameSaved start (readerResultMemory start) := by
  have saved := (localSpanWords start).2.2
  cases result : SnappyReference.readLength start.place.bytes with
  | none => simpa only [readerResultMemory, result] using saved
  | some pair =>
    obtain ⟨n, used⟩ := pair
    rw [readerResultMemory, result]
    have updated := saved.writeLocal (slot := 12) (by decide) (by decide) (BitVec.ofNat 64 n)
    exact updated.writeLocal (slot := 13) (by decide) (by decide) (BitVec.ofNat 64 used)

theorem readerResultWord {start : Invocation} {n used : Nat}
    (ok : SnappyReference.readLength start.place.bytes = some (n, used)) :
    (readerResultMemory start).read64 (start.place.stackAt 96) = BitVec.ofNat 64 n := by
  rw [readerResultMemory, ok]
  have result := stackSlotRead start.place ((beforeReaderMemory start).write64 (start.place.stackAt 96) (BitVec.ofNat 64 n))
    12 13 (BitVec.ofNat 64 used) (by decide) (by decide)
  exact result.trans (write64_read64_same _ _ _)

theorem readerUsedWord {start : Invocation} {n used : Nat}
    (ok : SnappyReference.readLength start.place.bytes = some (n, used)) :
    (readerResultMemory start).read64 (start.place.stackAt 104) = BitVec.ofNat 64 used := by
  rw [readerResultMemory, ok]
  exact write64_read64_same _ _ _

theorem childMemory {start : Invocation} (cursor : Cursor start) {ret : CallState}
    (memory : cursor.memory = beforeReaderMemory start)
    (ref : callReference (readerInvocation cursor) ret) :
    readGpr ret.machine 10 = some (readerStatus start) ∧ RAMAgrees (readerResultMemory start) ret.machine := by
  have oldRAM := cursor.ram
  rw [memory] at oldRAM
  unfold callReference at ref
  change (match SnappyReference.readLength start.place.bytes with
    | none => readGpr ret.machine 10#5 = some 2#64 ∧ ret.machine.mem = cursor.machine.mem
    | some (n, used) => readGpr ret.machine 10#5 = some 0#64 ∧
      RAMAgrees (referenceMemory (readerInvocation cursor) n used) ret.machine) at ref
  cases outcome : SnappyReference.readLength start.place.bytes with
  | none =>
    rw [outcome] at ref
    simp only [readerStatus, readerResultMemory, outcome, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact ⟨ref.1, by intro a mapped; rw [ref.2]; exact oldRAM a mapped⟩
  | some pair =>
    obtain ⟨n, used⟩ := pair
    rw [outcome] at ref
    simp only [readerStatus, readerResultMemory, outcome, Option.isSome_some, ite_true]
    refine ⟨ref.1, ?_⟩
    have ram := ref.2
    change RAMAgrees ((cursor.memory.write64 (start.place.stackAt 96) (BitVec.ofNat 64 n)).write64
      (start.place.stackAt 96 + 8#64) (BitVec.ofNat 64 used)) ret.machine at ram
    rwa [memory, stackAt_add start.place 96 8] at ram

structure ReaderReturned (start : Invocation) (ready after : Cursor start) (steps : Nat) (trace : List Event) : Prop where
  actual : callRuns (readerInvocation ready) (Snappy.ReadLength.RISCV64.withMachine (readerInvocation ready) after.machine) steps trace
  observedTrace : trace = Snappy.ReadLength.RISCV64.invocationTrace (readerInvocation ready)
  bound : steps ≤ 84
  status : after.cpu.reg 10 = readerStatus start
  pc : after.cpu.pc = start.place.code + 44#64
  sp : after.cpu.reg 2 = start.place.stack.base
  length : ∀ n used, SnappyReference.readLength start.place.bytes = some (n, used) →
    after.memory.read64 (start.place.stackAt 96) = BitVec.ofNat 64 n
  output : after.cpu.reg 9 = start.place.output
  memory : after.memory = readerResultMemory start
  preserved : Snappy.ReadLength.RISCV64.RegisterFrame ready.cpu after.cpu
  footprint : callFootprint (readerInvocation ready)
    (Snappy.ReadLength.RISCV64.withMachine (readerInvocation ready) after.machine) trace

theorem runReader (verified : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract) {start : Invocation}
    (entry : Entry start) (ready : Cursor start) (cpu : ready.cpu = beforeReaderCPU start)
    (memory : ready.memory = beforeReaderMemory start) :
    ∃ after : Cursor start, ∃ steps trace, ReaderReturned start ready after steps trace := by
  let call := readerInvocation ready
  have checked := callEntryReady entry ready cpu memory
  obtain ⟨final, steps, trace, actual⟩ := verified.terminates call checked
  obtain ⟨bound, reference, footprint, _, _⟩ := verified.correct checked actual
  obtain ⟨canonical, v, ran, regs, pc, preserves, effects, _, _⟩ :=
    invocationFetched call checked.1 checked.2.1 checked.2.2.1
  have sameTarget : canonical.regs.get? .PC = some (call.view.reg 1#5) := regs.pc.trans (congrArg some pc)
  have same := (actual.2.2.2).unique ran actual.2.2.1 sameTarget (callerOutside checked.1)
  have projected : RegistersAgree final.machine v := same.1.symm ▸ regs
  have system : SystemRegistersAgree ready.machine final.machine := same.1.symm ▸ effects
  obtain ⟨status, ram⟩ := childMemory ready memory reference
  have span := stackWithin entry (offset := 96) (width := 16) (by decide) (by decide)
  let after : Cursor start :=
    { machine := final.machine
      cpu := v
      memory := readerResultMemory start
      registers := projected
      ram := ram
      system := ready.system.trans system
      permissions := resultPermissions start memory
      cells := by
        intro a outside
        rw [resultCells entry (fun inside => outside (Or.inl inside)), ← memory]
        exact ready.cells a outside
      abi := by
        intro r saved
        have readerKeeps : Snappy.ReadLength.RISCV64.PreservedRegister r := by
          rcases saved with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Snappy.ReadLength.RISCV64.PreservedRegister <;> decide
        exact (preserves r readerKeeps).trans (ready.abi r saved)
      raw := by
        intro a outside
        have apart : ¬call.call.output.contains a 1 := fun inside => outside (Or.inl (containsSubregion span inside))
        exact (footprint.2 a apart).trans (ready.raw a outside) }
  obtain ⟨_, _, _, oldStack, oldReturn, resultPointer⟩ := readerRegisters start
  have frame : Snappy.ReadLength.RISCV64.RegisterFrame ready.cpu after.cpu := preserves
  have unchanged : final = Snappy.ReadLength.RISCV64.withMachine call after.machine := actual.1
  refine ⟨after, steps, trace, ?_, same.2, bound, ?_, ?_, ?_, ?_, ?_, rfl, frame, ?_⟩
  · rwa [← unchanged]
  · exact Option.some.inj ((projected.gprs 10).symm.trans status)
  · exact pc.trans (by change ready.cpu.reg 1#5 = _; rw [cpu]; exact oldReturn)
  · exact (frame 2 (by unfold Snappy.ReadLength.RISCV64.PreservedRegister; decide +kernel)).trans (by rw [cpu]; exact oldStack)
  · intro n used result
    exact readerResultWord result
  · exact (frame 9 (by unfold Snappy.ReadLength.RISCV64.PreservedRegister; decide +kernel)).trans (by rw [cpu]; exact resultPointer)
  · rwa [← unchanged]

end Snappy.Uncompress.RISCV64
