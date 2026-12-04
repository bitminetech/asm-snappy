import SnappyProofs.FrameUncompress.RISCV64BlockEntry
import SnappyProofs.FrameUncompress.RISCV64Saved
import SnappyProofs.UncompressBlock.RISCV64Execution
import SnappyProofs.UncompressBlock.RISCV64OwnershipBody
import SnappyProofs.UncompressBlock.RISCV64Expected

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Event separatedPoint containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion)
open Snappy.UncompressBlock.RISCV64
  (AbiPreserved ByteView Footprint PreservedRegister modeledReference statusValue publicSchedule instructionBound)

abbrev blockExpected := Snappy.UncompressBlock.RISCV64.expected

def blockResult {start : Invocation} (before : Cursor start) (src size dst len : Nat) : Option ByteArray :=
  (modeledReference (blockInvocation before src size dst len)).toOption

structure BlockReturned (start : Invocation) (before after : Cursor start) (src size dst len : Nat) : Prop where
  path : Path start.place.code (publicSchedule (blockPlacement start.place src size dst len)) before.machine after.machine
  footprint : Footprint (blockInvocation before src size dst len) (publicSchedule (blockPlacement start.place src size dst len))
  steps : (publicSchedule (blockPlacement start.place src size dst len)).length ≤
    instructionBound (blockInvocation before src size dst len)
  coverage : ∀ bytes, blockResult before src size dst len = some bytes →
    Snappy.UncompressBlock.RISCV64.PrefixCovered (start.place.output + BitVec.ofNat 64 dst)
      (publicSchedule (blockPlacement start.place src size dst len)) bytes.size
  pc : after.cpu.pc = start.place.code + 320#64
  status : after.cpu.reg 10 = statusValue (blockResult before src size dst len).isSome
  registers : ∀ r, PreservedRegister r → after.cpu.reg r = before.cpu.reg r
  cells : ∀ address, ¬(blockPlacement start.place src size dst len).output.contains address 1 →
    after.memory.cells address = before.memory.cells address
  output : ∀ bytes, blockResult before src size dst len = some bytes →
    bytes.size = len ∧ ByteView after.memory (start.place.output + BitVec.ofNat 64 dst) bytes
  frame : FrameSaved start before.memory → FrameSaved start after.memory
  stackWords : ∀ i : Fin 16, after.memory.read64 (stackSlot start.place i) = before.memory.read64 (stackSlot start.place i)

theorem blockReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    {src size dst len : Nat} (state : BlockReady start before src size dst len)
    (certified : SnappyProofs.Equal blockExpected) :
    ∃ after : Cursor start, BlockReturned start before after src size dst len := by
  let call := blockInvocation before src size dst len
  let child := blockPlacement start.place src size dst len
  let checked := blockEntry entry before state
  obtain ⟨endView, trace, bounded, schedule, witness, done⟩ := Snappy.UncompressBlock.RISCV64.executes checked
  let final : BlockInvocation := ⟨child, endView⟩
  have actual : Snappy.UncompressBlock.RISCV64.callRuns call final trace.length trace :=
    ⟨rfl, done.live.registers, done.live.ram, witness.1, done.returnPC, rfl⟩
  obtain ⟨_, ref, footprint, _, _⟩ := certified.correct checked actual
  have geo := blockGeometry entry state
  have frame : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
  have stackOut : start.place.frame.disjoint start.place.outputBytes := by
    have separation := entry.mutableSeparate
    unfold Placement.mutable at separation
    exact (List.pairwise_cons.mp separation).1 _ (by simp)
  let after : Cursor start :=
    { machine := endView.machine
      cpu := endView.registers
      memory := endView.memory
      registers := done.live.registers
      ram := done.live.ram
      system := before.system.trans done.live.system
      permissions := blockPermissions before done.live.permissions
      cells := by
        intro address outside
        exact (done.live.cells address (fun within => outside
          ⟨start.place.outputBytes, by simp [Placement.mutable], containsSubregion geo.output within⟩)).trans
          (before.cells address outside)
      raw := by
        intro address outside
        exact (done.live.raw address (fun within => outside
          ⟨start.place.outputBytes, by simp [Placement.mutable], containsSubregion geo.output within⟩)).trans
          (before.raw address outside) }
  have stackCells (addr : Addr) (owned : start.place.frame.contains addr 1) :
      after.memory.cells addr = before.memory.cells addr := by
    apply done.live.cells
    intro hit
    exact separatedPoint stackOut owned (containsSubregion geo.output hit)
  have stackWords (i : Fin 16) : after.memory.read64 (stackSlot start.place i) = before.memory.read64 (stackSlot start.place i) := by
    apply read64_eq_of_cells
    intro j small
    have within := (stackRowAddress entry before.cpu state.sp i).2.1
    exact stackCells _ (Snappy.GetUncompressedLength.RISCV64.containedAt (entryMutable entry frame) within small).2
  refine ⟨after, ?_, ?_, schedule ▸ bounded, ?_, done.returnPC.trans state.ra, done.status, done.abi, done.live.cells, ?_,
    fun saved i small => (stackWords ⟨i, by omega⟩).trans (saved i small), stackWords⟩
  · exact schedule ▸ linkBlock witness.1
  · exact schedule ▸ footprint
  · intro bytes success
    apply Snappy.UncompressBlock.RISCV64.public_schedule_covers_result checked
    rw [← Snappy.UncompressBlock.RISCV64.reference_option checked]
    exact success
  · intro bytes result
    exact ⟨(ref.2 bytes result).1, done.output bytes result⟩

end Snappy.FrameUncompress.RISCV64
