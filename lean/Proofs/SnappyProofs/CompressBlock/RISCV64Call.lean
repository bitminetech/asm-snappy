import SnappyProofs.CompressBlock.RISCV64Path
import SnappyProofs.CompressBlock.RISCV64CallBody
import SnappyProofs.CompressBlock.RISCV64CallHistory

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event Region containsOffset separatedPoint)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)
open Snappy.GetUncompressedLength.RISCV64 (containedAt)
open SnappyProofs.ARM64Memory

set_option maxRecDepth 65536
set_option maxHeartbeats 26000000

private theorem mappedByte (m : Memory) (a : Addr) (permit : m.canWrite a 1 = true) :
    (m.perm a).isSome = true := by
  cases permission : m.perm a with
  | some _ => rfl
  | none => simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, permission] at permit

private theorem cursorWriteOutside {start : Call} (entry : Entry image start)
    (memory : Memory) (address value : Addr) (outside : ¬start.cursorRegion.contains address 1) :
    (memory.write64 start.cursor value).cells address = memory.cells address := by
  apply write64_cells_outside
  intro i lane equal
  apply outside
  rw [equal]
  exact (containedAt (entry.regions start.cursorRegion (by simp)) (cursorSpan entry) lane).2

private theorem exactOutsideRaw {start : Call} (entry : Entry image start) (after : Cursor start)
    (a : Addr) (outsideCursor : ¬start.cursorRegion.contains a 1) (outsideScratch : ¬start.scratchRegion.contains a 1)
    (outsideStack : ¬start.stackRegion.contains a 1) (cell : after.memory.cells a = start.memory.cells a) :
    after.machine.mem.get? a.toNat = start.machine.mem.get? a.toNat := by
  by_cases inside : start.targetRegion.contains a 1
  · have atEntry := startCursor entry
    have allowed := (entry.grants.write start.machine start.memory a 1 (fun _ _ => rfl)
      ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩
      (.inr (.inr (.inl inside))) (.inl rfl)).accessible
    have stableAccess : after.memory.canWrite a 1 = true := (after.permissions.2.1 a 1).trans allowed
    rw [after.ram a (mappedByte after.memory a stableAccess), entry.ram a (mappedByte start.memory a allowed)]
    unfold Arm64.Memory.read8
    rw [cell]
  · apply after.raw
    exact fun h => h.elim outsideCursor (fun others =>
      others.elim outsideScratch (fun last => last.elim inside outsideStack))

private theorem encodingFits {start : Call} {encoded : ByteArray}
    (tight : encoded.size ≤ start.input.length + start.input.length / 15 + 1) :
    encoded.size ≤ start.targetRegion.size := by
  change encoded.size ≤ 3 + start.input.length + start.input.length / 6
  omega

structure CompletedCall (start : Call) (after : Cursor start) (encoded : ByteArray) (trace : List Event) : Prop where
  ran : Path image start.code trace start.machine after.machine
  returned : after.cpu.pc = start.view.reg 1
  abi : ∀ r, Preserved r → after.cpu.reg r = start.view.reg r
  status : after.cpu.reg 10 = 0#64
  published : after.memory.read64 start.cursor = start.target + BitVec.ofNat 64 encoded.size
  correct : SnappyReference.blockElementsEncoding start.input.toByteArray encoded
  tight : encoded.size ≤ start.input.length + start.input.length / 15 + 1
  contents : PrefixReadback start after.memory encoded
  outside : ∀ a, ¬start.cursorRegion.contains a 1 → ¬start.scratchRegion.contains a 1 →
    ¬start.stackRegion.contains a 1 → ¬(⟨start.target, encoded.size⟩ : Region).contains a 1 →
    after.memory.cells a = start.memory.cells a ∧ after.machine.mem.get? a.toNat = start.machine.mem.get? a.toNat
  cost : trace.length ≤ retirementBound start.input.length
  owns : OwnsEvents (fun a => Borrowed start a 1) [] trace
  plan : ∃ bodyTrace,
    CallBodyPlan start bodyTrace encoded ∧
    trace = ((prologueTrace start ++ inputTrace start) ++ bodyTrace) ++ publicationTrace start

/-- Execute from the real call entry to the real return, with the
published output, ABI state, exact memory frame and prior-write history. -/
theorem compressBlockCall {start : Call} (entry : Entry image start) :
    ∃ after : Cursor start, ∃ encoded trace, CompletedCall start after encoded trace := by
  obtain ⟨saves, savedPath, stackRegs, stackMem⟩ := frameReplay entry
  obtain ⟨inputs, inputPath, ready, inputMem⟩ := loadInputsExact entry saves stackRegs stackMem
  let head := prologueTrace start ++ inputTrace start
  have prefixRun : Path image start.code head start.machine inputs.machine :=
    Path.append savedPath inputPath
  have owned : OwnsEvents (fun a => Borrowed start a 1) [] head :=
    (ownsPrologue start []).append (ownsInputs entry _)
  obtain ⟨output, encoded, bodyTrace, body⟩ := callBody entry inputs ready head
  have fits : encoded.size ≤ start.targetRegion.size := encodingFits body.tight
  have validTarget := entry.regions start.targetRegion (by simp)
  have writtenLane (i : Nat) (inside : i < encoded.size) :
      start.targetRegion.contains (start.target + BitVec.ofNat 64 i) 1 :=
    containsOffset validTarget (by omega) (by decide)
  have liveFrame : FrameSaved start output.memory := by
    apply savedFrameReadback entry ready.frame
    intro address stackLane
    apply body.outside address (fun inScratch => separatedPoint (entry.stackSeparate start.scratchRegion (by simp))
      stackLane inScratch)
    intro i inside equal
    exact separatedPoint (entry.stackSeparate start.targetRegion (by simp)) stackLane (equal.symm ▸ writtenLane i inside)
  have cursor : output.cpu.reg 20 = start.cursor :=
    (body.keeps 20 (by unfold PublishKeeps; decide)).trans ready.cursor
  have stack : output.cpu.reg 2 = start.stackRegion.base :=
    (body.keeps 2 (by unfold PublishKeeps; decide)).trans ready.stack
  have link : output.cpu.reg 1 = start.view.reg 1 :=
    (body.keeps 1 (by unfold PublishKeeps; decide)).trans ready.link
  have saved (r : Reg) (needed : r = 3 ∨ r = 4 ∨ r = 8) : output.cpu.reg r = start.view.reg r := by
    have preserve : PublishKeeps r := by
      rcases needed with rfl | rfl | rfl <;> unfold PublishKeeps <;> decide
    exact (body.keeps r preserve).trans (ready.fixed r needed)
  obtain ⟨after, finalTrace, published⟩ := publish entry output body.pc cursor stack link saved liveFrame
  let first := head ++ bodyTrace
  let trace := first ++ finalTrace
  have ran : Path image start.code trace start.machine after.machine :=
    Path.append (Path.append prefixRun body.ran) published.run
  refine ⟨after, encoded, trace, ⟨ran, published.returned, published.preserved, published.status,
    ?_, body.correct, body.tight, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [published.memory, write64_read64_same, body.output]
  · intro i byte got
    have iFit := (List.getElem?_eq_some_iff.mp got).1
    rw [byteArrayListLength] at iFit
    have outside : ¬start.cursorRegion.contains (start.target + BitVec.ofNat 64 i) 1 :=
      fun cursorByte => separatedPoint entry.cursorTarget cursorByte (writtenLane i iFit)
    have stable := cursorWriteOutside entry output.memory (start.target + BitVec.ofNat 64 i) (output.cpu.reg 21) outside
    rw [published.memory]
    unfold Arm64.Memory.read8
    rw [stable]
    exact body.readback i byte got
  · intro address noCursor noScratch noStack noOutput
    have emittedRegion : (⟨start.target, encoded.size⟩ : Region).valid := by
      unfold Region.valid at validTarget ⊢
      exact Nat.le_trans (Nat.add_le_add_left fits _) validTarget
    have outside (i : Nat) (inside : i < encoded.size) : address ≠ start.target + BitVec.ofNat 64 i := by
      intro same
      apply noOutput
      rw [same]
      exact containsOffset emittedRegion (by change i + 1 ≤ encoded.size; omega) (by decide)
    have view : after.memory.cells address = start.memory.cells address := by
      rw [published.memory, cursorWriteOutside entry output.memory address (output.cpu.reg 21) noCursor]
      rw [body.outside address noScratch outside, inputMem, stackMem]
      exact frameOutside entry (by decide) address noStack
    exact ⟨view, exactOutsideRaw entry after address noCursor noScratch noStack view⟩
  · have bodyTime := body.cost
    have afterTime := published.steps
    simp only [trace, first, head, List.length_append, afterTime,
      show (prologueTrace start).length = 12 from rfl, show (inputTrace start).length = 6 from rfl]
    unfold bodySteps retirementBound at *
    rw [Nat.sub_zero] at bodyTime
    have weights : 160 + 90 * start.input.length ≤ 200 + 100 * start.input.length := by omega
    have comparison := Nat.mul_le_mul_right start.input.length weights
    omega
  · have visited : OwnsEvents (fun a => Borrowed start a 1) [] first := owned.append body.owns
    have savedEarly (slot : Nat) (inside : slot < 11) (lane : Nat) (fits : lane < 8) :
        Snappy.UncompressBlock.RISCV64.Covers first (frameAddress start slot + BitVec.ofNat 64 lane) :=
      ((prologueCovered start inside fits).extend (later := inputTrace start)).extend
    have finalOwn := ownsPublication start first savedEarly
    rw [← published.exactTrace] at finalOwn
    exact visited.append finalOwn

  · exact ⟨bodyTrace, body.plan, by simp only [trace, first, head, published.exactTrace]⟩

/-- The full spatial and chronological contract for one admitted
invocation through the fetched return. -/
theorem executes (start : Call) (entry : Entry image start) :
    ∃ machine cpu memory encoded trace, Result image start machine cpu memory encoded trace := by
  obtain ⟨after, encoded, trace, complete⟩ := compressBlockCall entry
  exact ⟨after.machine, after.cpu, after.memory, encoded, trace, complete.ran, complete.returned,
    after.registers, after.ram, after.system, after.permissions, complete.abi, complete.status, complete.published,
    complete.correct, complete.tight, complete.contents, complete.outside, complete.cost,
    after.completedScope entry complete.ran complete.returned, complete.owns⟩

end Snappy.CompressBlock.RISCV64
