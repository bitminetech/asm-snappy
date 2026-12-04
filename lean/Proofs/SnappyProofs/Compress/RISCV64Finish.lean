import SnappyProofs.Compress.RISCV64Readback
import SnappyProofs.Compress.RISCV64Loop

noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

namespace Snappy.Compress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containsSubregion)
open SnappyProofs.ARM64Memory

theorem outputMetadataByte {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (allowed : ProducesOutput start.place) (offset i : Nat) (floor : 8 ≤ offset)
    (inside : offset + i + 1 ≤ 24) :
    (metadataRegion start.place).contains ((start.place.output.base + BitVec.ofNat 64 offset) + BitVec.ofNat 64 i) 1 := by
  have length := allowed.2.2
  have cap : 24 ≤ start.place.outputCapacity := by unfold requiredCapacity at length; omega
  have metadataValid := (metadataGeometry entry cap).1
  have addr : start.place.output.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i =
      (metadataRegion start.place).base + BitVec.ofNat 64 (offset + i - 8) := by
    unfold metadataRegion
    change start.place.output.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i =
      start.place.output.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 (offset + i - 8)
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    rw [show 8 + (offset + i - 8) = offset + i by omega]
  rw [addr]
  exact containsOffset metadataValid (by change offset + i - 8 + 1 ≤ 16; omega) (by decide)

theorem metadataWithin {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (allowed : ProducesOutput start.place) :
    start.place.output.contains (metadataRegion start.place).base 16 := by
  have cap := allowed.2.2
  unfold requiredCapacity at cap
  have output := entry.outputGeometric.2
  exact containsOffset (entry.valid start.place.output (by simp)) (by omega : 8 + 16 ≤ start.place.output.size)
    (by decide)

theorem publishOutside {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (allowed : ProducesOutput start.place) (m : Memory) (size : Nat) (a : Addr)
    (outside : ¬(metadataRegion start.place).contains a 1) :
    (publishMemory start.place m size).cells a = m.cells a := by
  have away (off : Nat) (floor : 8 ≤ off) (cap : off + 8 ≤ 24) :
      ∀ i < 8, a ≠ (start.place.output.base + BitVec.ofNat 64 off) + BitVec.ofNat 64 i := by
    intro i fits collision
    exact outside (collision.symm ▸ outputMetadataByte entry allowed off i floor (by omega))
  unfold publishMemory
  rw [write64_cells_outside _ _ _ _ (away 16 (by decide) (by decide)),
    write64_cells_outside _ _ _ _ (away 8 (by decide) (by decide))]

theorem publishFrameSaved {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (m : Memory) (size : Nat) (allowed : ProducesOutput start.place) (saved : FrameSaved start m) :
    FrameSaved start (publishMemory start.place m size) := by
  intro slot before
  rw [← saved slot before]
  apply read64_eq_of_cells
  intro i small
  rw [stackAt_add]
  apply publishOutside entry allowed
  intro metadata
  have inOutput := containsSubregion (metadataWithin entry allowed) metadata
  have inStack := stackWithin entry (by omega : 8 * slot + i + 1 ≤ 112) (by decide : 0 < 1)
  exact separatedPoint (outputStackSeparate entry) inOutput inStack

theorem preservedAfterPublish {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (allowed : ProducesOutput start.place) (size : Nat) (m : Memory) (bytes : List UInt8)
    (bound : bytes.length ≤ start.place.outputPayload.size) (before : placedBytes start.place m bytes) :
    placedBytes start.place (publishMemory start.place m size) bytes := by
  have amount := allowed.2.2
  have minCapacity : 56 ≤ requiredCapacity start.place := by unfold requiredCapacity; omega
  have positive : 24 < start.place.outputCapacity := by omega
  have ⟨_, metaOffset⟩ := metadataGeometry entry (Nat.le_of_lt positive)
  have payloadOffset : start.place.outputPayload.base.toNat = start.place.output.base.toNat + 24 := by
    change (start.place.output.base + BitVec.ofNat 64 24).toNat = _
    exact byteOffsetNat (entry.valid start.place.output (by simp))
      (by have amount := entry.outputGeometric.2; omega : 24 < start.place.output.size)
  intro i b picked
  rw [← before i b picked]
  unfold Arm64.Memory.read8
  rw [publishOutside entry allowed]
  intro overlap
  unfold Region.contains at overlap
  have element := (List.getElem?_eq_some_iff.mp picked).choose
  have index := byteOffsetNat (payloadValid entry positive) (by omega : i < start.place.outputPayload.size)
  rw [index, payloadOffset, metaOffset] at overlap
  change _ ∧ start.place.output.base.toNat + 24 + i + 1 ≤ start.place.output.base.toNat + 8 + 16 at overlap
  omega

theorem publishWords {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (allowed : ProducesOutput start.place) (cur : Cursor start) (old : Memory) (size : Nat)
    (exactMemory : cur.memory = publishMemory start.place old size) :
    RawWord cur.machine (start.place.output.base + 8) 24 ∧
    RawWord cur.machine (start.place.output.base + 16) (BitVec.ofNat 64 size) := by
  constructor
  · intro i small
    change cur.machine.mem.get? ((start.place.output.base + 8#64 + BitVec.ofNat 64 i).toNat) =
      some ((24#64 >>> (8 * i)).setWidth 8)
    have owned := outputMetadataByte entry allowed 8 i (by decide) (by omega)
    rw [bytesReadback entry cur _ (.inr (.inl ⟨allowed, owned⟩)), exactMemory]
    have outside : ∀ j < 8, start.place.output.base + 8#64 + BitVec.ofNat 64 i ≠
        start.place.output.base + 16#64 + BitVec.ofNat 64 j := by
      intro j inner collision
      rw [BitVec.add_assoc, BitVec.add_assoc] at collision
      have same := congrArg BitVec.toNat ((BitVec.add_right_inj start.place.output.base).mp collision)
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add] at same
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 + i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 + j < 2 ^ 64)] at same
      omega
    apply congrArg some
    change (publishMemory start.place old size).read8 (start.place.output.base + 8#64 + BitVec.ofNat 64 i) = _
    have unchanged : (publishMemory start.place old size).read8 (start.place.output.base + 8#64 + BitVec.ofNat 64 i) =
        (old.write64 (start.place.output.base + 8#64) 24).read8 (start.place.output.base + 8#64 + BitVec.ofNat 64 i) := by
      unfold publishMemory Arm64.Memory.read8
      rw [write64_cells_outside _ _ _ _ outside]
    rw [unchanged, write64ReadByte _ _ _ _ small]
    rfl
  · intro i small
    change cur.machine.mem.get? ((start.place.output.base + 16#64 + BitVec.ofNat 64 i).toNat) =
      some ((BitVec.ofNat 64 size >>> (8 * i)).setWidth 8)
    have owned := outputMetadataByte entry allowed 16 i (by decide) (by omega)
    rw [bytesReadback entry cur _ (.inr (.inl ⟨allowed, owned⟩)), exactMemory]
    exact congrArg some (write64ReadByte _ _ _ i small)

structure Finished (start : Invocation) (after : Cursor start) (serialized : List UInt8) : Prop where
  pc : after.cpu.pc = start.view.reg 1
  status : after.cpu.reg 10 = 0
  bytes : RawBytes after.machine start.place.outputPayload.base (outputBytes start.place serialized)
  words : RawWord after.machine (start.place.output.base + 8) 24 ∧
    RawWord after.machine (start.place.output.base + 16) (BitVec.ofNat 64 (outputBytes start.place serialized).length)
  abi : ∀ r, Encoder.Preserved r → after.cpu.reg r = start.view.reg r

def finishTrace (p : Placement) : List Event := publishTrace p ++ returnTrace p

theorem finishSuccess {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (allowed : ProducesOutput start.place) (cur : Cursor start) (serialized : List UInt8)
    (done : LoopDone start cur serialized) (stable : Untouched start.view cur.cpu) :
    ∃ after : Cursor start, Path raw start.place (finishTrace start.place) cur.machine after.machine ∧
      Finished start after serialized := by
  let size := (outputBytes start.place serialized).length
  obtain ⟨published, writes, position, flag, kept, memory⟩ :=
    publish entry cur done.pc done.registers size done.cursor allowed
  have sp : published.cpu.reg 2#5 = start.place.stack.base :=
    (kept 2 (by decide) (by decide) (by decide)).trans done.registers.stack
  have frame : FrameSaved start published.memory :=
    memory.symm ▸ publishFrameSaved entry cur.memory size allowed done.frame
  obtain ⟨restored, loads, lastPC, restoredWords, still⟩ := restoreFrame entry published position sp frame
  have safeSP : restored.cpu.reg 2#5 = start.place.stack.base := by
    rw [restoredWords, ite_eq_right (by decide : (2#5 : Reg) ∉ preservedWords)]
    exact sp
  have ra : restored.cpu.reg 1#5 = start.view.reg 1#5 := by
    rw [restoredWords, ite_eq_left (by decide : (1#5 : Reg) ∈ preservedWords)]
  obtain ⟨after, tail, pc, registers, endMem⟩ := returnToCaller entry restored lastPC safeSP ra
  have finalMemory : after.memory = publishMemory start.place cur.memory size := endMem.trans (still.trans memory)
  have bound : size ≤ start.place.outputPayload.size := by
    have payloadLength : size ≤ SnappyReference.blockBound start.place.bytes.length := done.budget
    have capacity := allowed.2.2
    unfold requiredCapacity SnappyReference.blockBound at *
    change size ≤ start.place.outputCapacity - 24
    omega
  refine ⟨after, .wrapper (writes.append (loads.append tail)), ⟨pc, ?_, ?_, publishWords entry allowed after _ _ finalMemory, ?_⟩⟩
  · change after.cpu.reg 10#5 = _
    rw [registers, ite_eq_right (by decide : (10#5 : Reg) ≠ 2#5), restoredWords,
      ite_eq_right (by decide : (10#5 : Reg) ∉ preservedWords)]
    exact flag
  · apply rawSerialize entry after allowed _ bound
    rw [finalMemory]
    exact preservedAfterPublish entry allowed size cur.memory _ bound done.bytes
  · intro r saved
    rw [registers]
    rcases encoderABIClass_of_preserved saved with restored | unchanged
    · rcases restored with spReg | savedReg
      · rw [ite_eq_left spReg, spReg]
      · by_cases isSP : r = 2#5
        · rw [ite_eq_left isSP, isSP]
        · rw [ite_eq_right isSP, restoredWords, ite_eq_left savedReg]
    · have diff (d : Reg) (changed : d ∈ changedRegisters) : r ≠ d := stableApart unchanged changed
      rw [ite_eq_right (diff 2#5 (by decide)), restoredWords, ite_eq_right (stableNotSaved unchanged)]
      exact (kept r (diff 5 (by decide)) (diff 6 (by decide)) (diff 10 (by decide))).trans
        (stable r unchanged)

end Snappy.Compress.RISCV64
