import SnappyProofs.FrameUncompress.RISCV64ReaderGrants

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Event WritableFetchGrants invocationTrace invocationFetched callFootprint)
open Snappy.GetUncompressedLength.RISCV64 (containedAt containsSubregion)

def readerValue {start : Invocation} (ready : Cursor start) (offset count : Nat) : Option (Nat × Nat) :=
  SnappyReference.readLength (readerInvocation ready offset count).call.bytes

def readerAfterMemory {start : Invocation} (ready : Cursor start) (offset count : Nat) : Memory :=
  match readerValue ready offset count with
  | none => ready.memory
  | some (n, used) => (ready.memory.write64 (stackSlot start.place 12) (BitVec.ofNat 64 n)).write64
      (stackSlot start.place 13) (BitVec.ofNat 64 used)

def readerReturnValue (result : Option (Nat × Nat)) : Addr := if result.isSome then 0#64 else 2#64

structure ReaderReturned (start : Invocation) (ready after : Cursor start) (offset count : Nat) : Prop where
  path : Path start.place.code (invocationTrace (readerInvocation ready offset count)) ready.machine after.machine
  footprint : callFootprint (readerInvocation ready offset count)
    (Snappy.ReadLength.RISCV64.withMachine (readerInvocation ready offset count) after.machine)
    (invocationTrace (readerInvocation ready offset count))
  bound : (invocationTrace (readerInvocation ready offset count)).length ≤ 84
  returned : after.cpu.pc = start.place.code + 268#64
  status : after.cpu.reg 10 = readerReturnValue (readerValue ready offset count)
  registers : Snappy.ReadLength.RISCV64.RegisterFrame ready.cpu after.cpu
  memory : after.memory = readerAfterMemory ready offset count
  frame : FrameSaved start ready.memory → FrameSaved start after.memory

theorem readerReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    {offset count : Nat} (ready : ReaderReady start before offset count)
    (fetch : WritableFetchGrants (readerInvocation before offset count))
    (theoremChecked : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract) :
    ∃ after : Cursor start, ReaderReturned start before after offset count := by
  let c := readerInvocation before offset count
  let trace := invocationTrace c
  have parent := readerCallEntry entry before ready fetch
  obtain ⟨machine, cpu, execution, regs, pc, keeps, system, outside, reference⟩ :=
    invocationFetched c parent.1 parent.2.1 fetch
  have endPC := regs.pc.trans (congrArg some pc)
  have done : Snappy.ReadLength.RISCV64.callRuns c (Snappy.ReadLength.RISCV64.withMachine c machine) trace.length trace :=
    ⟨rfl, rfl, endPC, execution⟩
  obtain ⟨bounded, _, footprint, _, _⟩ := theoremChecked.correct parent done
  have memory : RAMAgrees (readerAfterMemory before offset count) machine ∧
      cpu.reg 10 = readerReturnValue (readerValue before offset count) := by
    show RAMAgrees (readerAfterMemory before offset count) machine ∧ _
    cases spec : readerValue before offset count with
    | none =>
      change SnappyReference.readLength c.call.bytes = none at spec
      unfold Snappy.ReadLength.RISCV64.decodedReference at reference
      rw [spec] at reference
      obtain ⟨status, same⟩ := reference
      refine ⟨?_, ?_⟩
      · unfold readerAfterMemory
        rw [show readerValue before offset count = none from spec]
        intro a mapped
        rw [show machine.mem = before.machine.mem from same]
        exact before.ram a mapped
      · simpa [readerReturnValue, show readerValue before offset count = none from spec] using status
    | some pair =>
      obtain ⟨n, used⟩ := pair
      change SnappyReference.readLength c.call.bytes = some (n, used) at spec
      unfold Snappy.ReadLength.RISCV64.decodedReference at reference
      rw [spec] at reference
      obtain ⟨status, wr⟩ := reference
      unfold Snappy.ReadLength.RISCV64.referenceMemory at wr
      change RAMAgrees (((before.memory.write64 (stackSlot start.place 12) (BitVec.ofNat 64 n))).write64
        (stackSlot start.place 12 + 8#64) (BitVec.ofNat 64 used)) machine at wr
      rw [slotWordNext _ 12 (by decide)] at wr
      rw [readerAfterMemory, show readerValue before offset count = some (n, used) from spec]
      refine ⟨wr, ?_⟩
      exact status
  have permission : ∀ a, (readerAfterMemory before offset count).perm a = before.memory.perm a := by
    intro a
    unfold readerAfterMemory
    cases readerValue before offset count with
    | none => rfl
    | some pair => exact (write64_perm _ _ _ _).trans (write64_perm _ _ _ _)
  have keepsRead : ∀ a n, before.memory.canRead a n = true → (readerAfterMemory before offset count).canRead a n = true := by
    intro a n holds
    unfold readerAfterMemory
    cases readerValue before offset count with
    | none => exact holds
    | some pair => exact write64_keeps_readable _ _ _ a n (write64_keeps_readable _ _ _ a n holds)
  have resultRoom := stackContained entry (offset := 96) (length := 16) (by decide)
  let after : Cursor start :=
    { machine := machine
      cpu := cpu
      memory := readerAfterMemory before offset count
      registers := regs
      ram := memory.1
      system := before.system.trans system
      permissions :=
        ⟨fun a n h => keepsRead a n (before.readable a n h),
         fun a n => (allPerm_eq permission _ a n).trans (before.permissions.2.1 a n),
         fun a n => (allPerm_eq permission _ a n).trans (before.permissions.2.2 a n)⟩
      cells := by
        intro a unowned
        unfold readerAfterMemory
        cases readerValue before offset count with
        | none => exact before.cells a unowned
        | some pair =>
          have frame : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
          have apart (slot : Fin 16) (i : Nat) (small : i < 8) :
              a ≠ stackSlot start.place slot + BitVec.ofNat 64 i := by
            intro eq
            have area := (stackRowAddress entry before.cpu ready.sp slot).2.1
            have lane := (containedAt (entryMutable entry frame) area small).2
            exact unowned ⟨_, frame, eq.symm ▸ lane⟩
          exact (write64_cells_outside _ _ _ _ (apart 13)).trans
            ((write64_cells_outside _ _ _ _ (apart 12)).trans (before.cells a unowned))
      raw := by
        intro a far
        have separated : ¬c.call.output.contains a 1 := by
          intro withinOutput
          exact far ⟨start.place.frame, by simp [Placement.mutable], containsSubregion resultRoom withinOutput⟩
        exact (outside a separated).trans (before.raw a far) }
  refine ⟨after, linkReader execution, footprint, bounded, pc.trans ready.ra, memory.2, keeps, rfl, ?_⟩
  intro saved
  change FrameSaved start (readerAfterMemory before offset count)
  unfold readerAfterMemory
  cases readerValue before offset count with
  | none => exact saved
  | some pair =>
    obtain ⟨n, used⟩ := pair
    exact (saved.writeLocal (slot := 12) (by decide) (by decide) (BitVec.ofNat 64 n)).writeLocal
      (slot := 13) (by decide) (by decide) (BitVec.ofNat 64 used)

end Snappy.FrameUncompress.RISCV64
