import SnappyProofs.FrameCompress.RISCV64HeaderReadback
import SnappyProofs.FrameCompress.RISCV64GateReplay
import SnappyProofs.FrameCompress.RISCV64Deterministic

noncomputable section

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event separatedPoint containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion)
open Snappy.FrameCompress (EncodedChunks)
open EthLib.Networking.Snappy (streamIdentifier)

def wholeSuccessTrace (p : Placement) (inside : List Event) :=
  capacityTrace p ++ (beginTrace p ++ (inside ++ (publishTrace p ++ returnTrace p)))

structure ReturnedFrame (s : Invocation) (after : Cursor s) (framed : List UInt8) (trace : List Event) : Prop where
  pc : after.cpu.pc = s.view.reg 1
  success : after.cpu.reg 10#5 = 0#64
  sp : after.cpu.reg 2#5 = s.view.reg 2#5
  saved : ∀ r ∈ preservedWords, after.cpu.reg r = s.view.reg r
  fixed : FixedRegs s.view after.cpu
  reference : SnappyReference.frameEncoding s.place.bytes.toByteArray framed.toByteArray
  length : 24 + framed.length ≤ s.place.outputCapacity
  output : RawBytes after.machine s.place.outputPayload.base framed
  offsetHeader : RawWord after.machine (s.place.output.base + 8) 24
  lengthHeader : RawWord after.machine (s.place.output.base + 16) (BitVec.ofNat 64 framed.length)
  steps : trace.length ≤ 80 + (s.place.bytes.length / 65536 + 1) * roundBudget
  schedule : ∃ inside rounds, LoopSchedule s 0 34 inside rounds ∧ trace = wholeSuccessTrace s.place inside ∧
    framed = streamIdentifier ++ rounds

theorem succeed_frame {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place) :
    ∃ after : Cursor s, ∃ trace framed,
      Path s.place.code trace s.machine after.machine ∧ ReturnedFrame s after framed trace := by
  obtain ⟨gate, tested, decision, located, fixedGate, frameMem⟩ := establish_capacity entry
  have at84 : gate.cpu.pc = s.place.code + 84#64 := by
    simpa only [ite_eq_left space] using decision
  obtain ⟨ready, writesId, begun⟩ := begin_frame entry gate at84 located space
  have prepared : FrameSaved s ready.memory := by
    rw [begun.memory]
    exact identifier_saved entry space (by rw [frameMem]; exact frameSaved s)
  have capacity : 34 + remainingCost (s.place.bytes.length - 0) ≤ s.place.outputCapacity := by
    have enough := space.2
    unfold requiredCapacity SnappyReference.frameBound at enough
    have identifier : streamIdentifier.length = 10 := rfl
    unfold remainingCost
    simp only [Nat.sub_zero]
    omega
  obtain ⟨done, loops, data, count, live, finished⟩ :=
    run_packets entry space ready begun.pc (first_loop begun) (by omega) (by decide) capacity
  let framed := streamIdentifier ++ data
  have len : framed.length = 10 + data.length := by simp only [framed, List.length_append]; rfl
  have bound : 24 + framed.length ≤ s.place.outputCapacity := by have := finished.capacity; omega
  have cursor : done.cpu.reg 22 = s.place.output.base + BitVec.ofNat 64 (24 + framed.length) := by
    rw [finished.registers.cursor, len]
    congr 2 <;> omega
  obtain ⟨headers, published, at440, ok, keeps, outputMem⟩ :=
    publish_frame entry done finished.pc finished.registers.general.output cursor space
  have sp : headers.cpu.reg 2#5 = s.place.stack.base :=
    (keeps 2#5 (by decide) (by decide) (by decide)).trans finished.registers.general.stack
  have saved : FrameSaved s headers.memory := by
    rw [outputMem]
    exact publish_saved entry space (finished.saved prepared)
  obtain ⟨restored, reloaded, at458, reloadedRegs, reloadedMem⟩ := restoreFrame entry headers at440 sp saved
  have ra : restored.cpu.reg 1#5 = s.view.reg 1#5 := by
    rw [reloadedRegs, ite_eq_left (by decide : (1#5 : Reg) ∈ preservedWords)]
  have restoredSP : restored.cpu.reg 2#5 = s.place.stack.base := by
    rw [reloadedRegs, ite_eq_right (by decide : (2#5 : Reg) ∉ preservedWords)]
    exact sp
  obtain ⟨after, returned, link, regs, memory⟩ := returnToCaller entry restored at458 restoredSP ra
  have memoryFinal : after.memory = publishMem s.place done.memory framed.length :=
    memory.trans (reloadedMem.trans outputMem)
  have label := physicalHeader entry space after done.memory framed.length memoryFinal
  refine ⟨after, wholeSuccessTrace s.place loops, framed,
    tested.append (writesId.append (live.append (published.append (reloaded.append returned)))),
    ⟨link, ?_, ?_, ?_, ?_, ?_, bound, ?_, label.1, label.2, ?_, ⟨loops,data,finished.schedule,rfl,rfl⟩⟩⟩
  · rw [regs, ite_eq_right (by decide : (10#5 : Reg) ≠ 2#5), reloadedRegs,
      ite_eq_right (by decide : (10#5 : Reg) ∉ preservedWords)]
    exact ok
  · rw [regs, ite_eq_left rfl]
  · intro r member
    have neq : r ≠ 2#5 := by
      intro same
      subst r
      exact (by decide : (2#5 : Reg) ∉ preservedWords) member
    rw [regs, ite_eq_right neq, reloadedRegs, ite_eq_left member]
  · intro r fixed
    have separate : r ∉ preservedWords := (by decide +kernel : ∀ r, FixedReg r → r ∉ preservedWords) r fixed
    rw [regs, ite_eq_right (fixed.ne (by decide)), reloadedRegs, ite_eq_right separate]
    exact (keeps r (fixed.ne (by decide)) (fixed.ne (by decide)) (fixed.ne (by decide))).trans
      ((finished.fixed r fixed).trans ((begun.kept r (fixed.ne (by decide)) (fixed.ne (by decide))
        (fixed.ne (by decide)) (fixed.ne (by decide))).trans (fixedGate r fixed)))
  · have encoded := finished.encoded.frame_encoding
    rw [List.drop_zero] at encoded
    exact encoded
  · apply physical_frame_bytes entry space gate.memory (by omega)
    intro i inside
    have room : i < s.place.outputCapacity - 24 := by omega
    have out := containsOffset (output_valid entry space) (offset := i) (width := 1) (by
      change i + 1 ≤ s.place.outputCapacity - 24
      omega) (by decide)
    rw [memoryFinal, publish_preserves_payload entry space _ room,
      finished.output _ (containsSubregion (outputPayloadIn entry space) out), begun.memory, identifier_copy]
    unfold framed
    rw [copyMem_append]
    have point : s.place.outputPayload.base + BitVec.ofNat 64 streamIdentifier.length = s.place.output.base + 34#64 := by
      change s.place.output.base + 24#64 + 10#64 = _
      rw [BitVec.add_assoc]
      rfl
    rw [point]
  · have one := capacity_cost s.place
    have loop := finished.steps
    have total := finished.encoded.count
    have tile : count ≤ s.place.bytes.length / 65536 + 1 := by
      rw [List.length_drop, Nat.sub_zero, SnappyReference.frameDataChunkCount] at total
      change count = (s.place.bytes.length + 65536 - 1) / 65536 at total
      omega
    have bounded := Nat.mul_le_mul_right roundBudget tile
    have startCost : (beginTrace s.place).length ≤ 20 := by change 14 ≤ 20; decide
    have endCost : (publishTrace s.place).length ≤ 10 := by change 7 ≤ 10; decide
    have returnCost : (returnTrace s.place).length = 11 := rfl
    unfold wholeSuccessTrace
    simp only [List.length_append]
    omega

end Snappy.FrameCompress.RISCV64
