import SnappyProofs.Compress.RISCV64Prelude
import SnappyProofs.Compress.RISCV64LoopState
import SnappyProofs.Compress.RISCV64Publish

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

namespace Snappy.Compress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containsSubregion)
open SnappyProofs.ARM64Memory

theorem bytesReadback {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (address : Addr) (allowed : Writable start.place address 1) :
    cur.machine.mem.get? address.toNat = some (cur.memory.read8 address) := by
  have permission := (entry.grants.write cur.machine cur.memory address 1 cur.system cur.permissions allowed (.inl rfl)).accessible
  have mapped : (cur.memory.perm address).isSome = true := by
    unfold Arm64.Memory.canWrite at permission
    cases h : cur.memory.perm address <;> simp [Arm64.Memory.allPerm, h] at permission ⊢
  exact cur.ram address mapped

theorem writeByteOutside (m : Memory) (a dest : Addr) (byte : BitVec 8) (outside : a ≠ dest) :
    (m.write8 dest byte).cells a = m.cells a := by simp [Arm64.Memory.write8, outside]

theorem writeVarintOutside (bytes : List UInt8) (m : Memory) (base a : Addr)
    (outside : ∀ i < bytes.length, a ≠ base + BitVec.ofNat 64 i) :
    (writeVarint m base bytes).cells a = m.cells a := by
  induction bytes generalizing m base with
  | nil => rfl
  | cons byte rest ih =>
    unfold writeVarint
    have head : a ≠ base := by simpa using outside 0 (by simp)
    rw [ih _ _ (fun i small => by
      rw [BitVec.add_assoc]
      change a ≠ base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
      rw [← BitVec.ofNat_add]
      exact outside (1 + i) (by simp at *; omega))]
    exact writeByteOutside m a base byte.toBitVec head

theorem readByteWrite (memory : Memory) (destination address : Addr) (value : BitVec 8) :
    (memory.write8 destination value).read8 address =
      if address = destination then value else memory.read8 address := by
  by_cases same : address = destination <;> simp [Arm64.Memory.read8, Arm64.Memory.write8, same]

theorem writeVarintRead (bytes : List UInt8) (m : Memory) (base : Addr) (i : Nat) (b : UInt8)
    (picked : bytes[i]? = some b) (limit : bytes.length ≤ 5) :
    (writeVarint m base bytes).read8 (base + BitVec.ofNat 64 i) = b.toBitVec := by
  induction bytes generalizing m base i with
  | nil => simp at picked
  | cons byte rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at picked
      subst b
      unfold writeVarint Arm64.Memory.read8
      rw [show base + BitVec.ofNat 64 0 = base from BitVec.add_zero _]
      have apart (i : Nat) (small : i < rest.length) : base ≠ base + 1#64 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc]
        intro different
        have equal := (BitVec.add_right_inj base).mp ((BitVec.add_zero base).trans different)
        change (0#64 : Addr) = BitVec.ofNat 64 1 + BitVec.ofNat 64 i at equal
        rw [← BitVec.ofNat_add] at equal
        have nat := congrArg BitVec.toNat equal
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at limit; omega : 1 + i < 2 ^ 64)] at nat
        omega
      have cell : (writeVarint (m.write8 base byte.toBitVec) (base + 1#64) rest).cells base =
          (m.write8 base byte.toBitVec).cells base := writeVarintOutside _ _ _ _ apart
      change (match (writeVarint (m.write8 base byte.toBitVec) (base + 1#64) rest).cells base with
        | some (_, value) => value | none => 0#8) = _
      rw [cell]
      change (m.write8 base byte.toBitVec).read8 base = _
      simp [readByteWrite]
    | succ i =>
      change (writeVarint (m.write8 base byte.toBitVec) (base + 1#64) rest).read8
        (base + BitVec.ofNat 64 (i + 1)) = _
      rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i), ← BitVec.add_assoc]
      exact ih _ _ _ picked (by simp at limit; omega)

theorem prefixLength (p : Placement) : (prefixBytes p).length ≤ 5 :=
  EthLib.Networking.Proofs.Encoding.Varint.length_encodeAux_le _ _

theorem rawSerialize {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (allowed : ProducesOutput start.place) (bytes : List UInt8)
    (limit : bytes.length ≤ start.place.outputPayload.size)
    (observed : placedBytes start.place cur.memory bytes) :
    RawBytes cur.machine start.place.outputPayload.base bytes := by
  have minimum : 56 ≤ requiredCapacity start.place := by unfold requiredCapacity; omega
  have capacity := allowed.2.2
  have valid := payloadValid entry (by omega)
  intro i b picked
  have inside := (List.getElem?_eq_some_iff.mp picked).choose
  have hint : start.place.outputPayload.contains (start.place.outputPayload.base + BitVec.ofNat 64 i) 1 :=
    containsOffset valid (by omega) (by decide)
  rw [bytesReadback entry cur _ (.inr (.inr (.inl ⟨allowed, hint⟩))), observed i b picked]

theorem prefixFrameSaved {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (memory : Memory) (saved : FrameSaved start memory) (allowed : ProducesOutput start.place) :
    FrameSaved start (prefixMemory start.place memory) := by
  refine FrameSaved.writeLocal ?_ (slot := 10) (by decide : 9 ≤ 10) (by decide : 10 < 14) _
  intro slot prior
  rw [← saved slot prior]
  apply read64_eq_of_cells
  intro i small
  rw [stackAt_add]
  apply writeVarintOutside
  intro j within collision
  have count := (prefixLength start.place)
  have cap := allowed.2.2
  have minimum : 56 ≤ requiredCapacity start.place := by unfold requiredCapacity; omega
  have outputRange := outputPayloadWithin entry cap
  have outByte := containsOffset (payloadValid entry (by omega)) (by
    change j + 1 ≤ start.place.outputCapacity - 24
    omega) (by decide : 0 < 1)
  have stackByte := stackWithin entry (by omega : 8 * slot + i + 1 ≤ 112) (by decide : 0 < 1)
  exact separatedPoint (outputStackSeparate entry) (containsSubregion outputRange outByte)
    (collision ▸ stackByte)


theorem write64ReadByte (m : Memory) (dest value : Addr) (i : Nat) (inside : i < 8) :
    (m.write64 dest value).read8 (dest + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  have possible : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64.Memory.write64, readByteWrite, BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.add_right_inj] <;> rfl

theorem prefixPlaced {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (memory : Memory) (allowed : ProducesOutput start.place) :
    placedBytes start.place (prefixMemory start.place memory) (prefixBytes start.place) := by
  have minimum : 56 ≤ requiredCapacity start.place := by unfold requiredCapacity; omega
  have cap := allowed.2.2
  intro i byte picked
  have limit := (List.getElem?_eq_some_iff.mp picked).choose
  have showSize := prefixLength start.place
  have within := containsOffset (payloadValid entry (by omega))
    (by change i + 1 ≤ start.place.outputCapacity - 24; omega) (by decide : 0 < 1)
  have inOutput := containsSubregion (outputPayloadWithin entry cap) within
  have apart j (small : j < 8) :
      start.place.outputPayload.base + BitVec.ofNat 64 i ≠ start.place.stackAt 80 + BitVec.ofNat 64 j := by
    intro same
    have stackByte := stackWithin entry (by omega : 80 + j + 1 ≤ 112) (by decide : 0 < 1)
    rw [same, stackAt_add] at inOutput
    exact separatedPoint (outputStackSeparate entry) inOutput stackByte
  have unchanged : (prefixMemory start.place memory).read8 (start.place.outputPayload.base + BitVec.ofNat 64 i) =
      (writeVarint memory start.place.outputPayload.base (prefixBytes start.place)).read8
        (start.place.outputPayload.base + BitVec.ofNat 64 i) := by
    unfold prefixMemory Arm64.Memory.read8
    rw [write64_cells_outside _ _ _ _ apart]
  rw [unchanged]
  exact writeVarintRead _ _ _ _ _ picked showSize

theorem initializeLoop {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (allowed : ProducesOutput start.place) :
    ∃ after : Cursor start, Path raw start.place (startTrace start.place ++ prefixSchedule start.place)
      start.machine after.machine ∧ Untouched start.view after.cpu ∧ LoopState start after 0 [] := by
  obtain ⟨ready, setup, pc, regs, kept, mem⟩ := readyForPrefix entry allowed
  obtain ⟨after, steps, endPC, endRegs, position, stable, result⟩ := makePrefix entry ready pc regs allowed
  have initialSaved : FrameSaved start ready.memory := mem.symm ▸ sizedFrameSaved start
  refine ⟨after, setup.append (.wrapper steps), kept.trans stable, ⟨endPC, endRegs, position, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [result]
    exact prefixFrameSaved entry _ initialSaved allowed
  · rw [result]
    unfold prefixMemory
    simpa [initialCursor, outputBytes] using write64_read64_same (writeVarint ready.memory start.place.outputPayload.base (prefixBytes start.place)) (start.place.stackAt 80) (initialCursor start.place)
  · rw [result]
    simpa [outputBytes] using prefixPlaced entry ready.memory allowed
  · exact Chunks.nil
  · have prefixBound := prefixLength start.place
    unfold outputBytes intermediateBudget SnappyReference.blockBound
    simp only [List.append_nil]
    split <;> omega

end Snappy.Compress.RISCV64
