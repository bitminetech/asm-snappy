import SnappyProofs.FrameUncompress.RISCV64ChunkReference
import SnappyProofs.FrameUncompress.RISCV64RawBody
import SnappyProofs.FrameUncompress.RISCV64PackedBody

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open Snappy.ReadLength.RISCV64 (Event)
open SnappyProofs.RISCV64Scalar
open EthLib.Networking.Snappy

def bodyCost (p : Placement) (width quota : Nat) (result : Except SnappyReference.Refusal ByteArray) : Nat :=
  width * (7 * p.bytes.size + 7 * p.length + 44) + 11 * answerCharge quota result + 220

private theorem identifierTraceCost (p : Placement) (used width : Nat) :
    (identifierPhaseTrace p used width).length ≤ 23 := by
  have each (i n : Nat) : (identifierTrace p (used + 4) i n).length ≤ 3 * n := by
    induction n generalizing i with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      unfold identifierTrace
      rw [List.length_append]
      have cost := ih (i + 1)
      change 3 + (if p.bytes[used + 4 + i]! = identifierByte i then _ else []).length ≤ _
      split
      · omega
      · simp only [List.length_nil]
        omega
  unfold identifierPhaseTrace
  rw [List.length_append]
  have cost := each 0 6
  split
  · simp only [List.length_append]
    split
    · change 2 + ((identifierTrace p (used + 4) 0 6).length + 3) ≤ 23
      omega
    · change 2 + ((identifierTrace p (used + 4) 0 6).length + 0) ≤ 23
      omega
  · change 2 ≤ 23
    decide

set_option maxRecDepth 18000 in
theorem replayBody {start : Invocation} (entry : Entry start)
    {origin front : Cursor start} {used size : Nat} {out : ByteArray} {tag : UInt8}
    (loop : LoopReady start origin used out)
    (dispatch : FrontReady start origin front used out.size tag size)
    (needs : out.size < start.place.length) (fits : used + 4 + size ≤ start.place.bytes.size)
    (present : ¬(used = 0 ∧ tag.toNat ≠ 255)) (allowed : ¬unsupportedTag tag)
    (reader : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract)
    (block : SnappyProofs.Equal blockExpected) (history : List Event) :
    ∃ after : Cursor start,
      Path start.place.code (dispatchedTrace start.place used size out tag) front.machine after.machine ∧
      Owned start.place history (dispatchedTrace start.place used size out tag) ∧
      AfterBody start after (used + 4 + size) out (bodyAnswer start.place used size out tag) ∧
      (dispatchedTrace start.place used size out tag).length ≤
        bodyCost start.place size (phaseQuota start.place out) (bodyAnswer start.place used size out tag) := by
  let p := start.place
  have room : ¬start.place.bytes.size < used + 4 + size := Nat.not_lt.mpr fits
  have full : ¬start.place.bytes.size < used + 4 := by omega
  have value := dispatch.body needs fits present allowed
  have code : front.cpu.pc = dispatchPC p tag size := by
    simpa only [frontPC, ite_eq_right (Nat.ne_of_lt needs), ite_eq_right full, ite_eq_right present,
      ite_eq_right allowed, ite_eq_right room] using dispatch.pc
  have keeps := frontKept loop.kept dispatch.registers
  unfold bodyCost dispatchedTrace bodyAnswer
  by_cases identifier : tag = streamIdentifierType
  · have lane : tag.toNat = 255 := congrArg UInt8.toNat identifier
    have pc : front.cpu.pc = start.place.code + 344#64 := by simpa only [dispatchPC, ite_eq_left lane] using code
    obtain ⟨after, path, owned, done⟩ := replayIdentifier entry loop dispatch.registers dispatch.memory
      pc value.2.1 value.1 fits history
    simp only [ite_eq_left identifier]
    refine ⟨after, path, owned, done, ?_⟩
    have cost := identifierTraceCost start.place used size
    omega
  · simp only [ite_eq_right identifier]
    have wrongTag : tag.toNat ≠ 255 := fun h => identifier (UInt8.toNat_inj.mp h)
    by_cases skips : 1 < tag.toNat
    · have pc : front.cpu.pc = start.place.code + 422#64 := by
        simpa only [dispatchPC, ite_eq_right wrongTag, ite_eq_left skips] using code
      obtain ⟨after, path, done⟩ := advanceLoop entry loop front size pc value.2.1 fits
        (LoopRegs.ofFront dispatch.registers) dispatch.memory keeps
      simp only [ite_eq_left skips]
      refine ⟨after, path, advanceOwned entry _, ?_, ?_⟩
      · change LoopReady start after _ (out ++ ByteArray.empty)
        simpa using done
      · change 3 ≤ _
        omega
    · simp only [ite_eq_right skips]
      by_cases short : size < 4
      · have pc : front.cpu.pc = start.place.code + 462#64 := by
          simpa only [dispatchPC, ite_eq_right wrongTag, ite_eq_right skips, ite_eq_left short] using code
        have agree : (if tag = compressedType then packedDataAnswer start.place used size (phaseQuota start.place out)
          else rawDataAnswer start.place used size (phaseQuota start.place out)) = .error .chunkLength := by
          split <;> simp only [rawDataAnswer, packedDataAnswer, ite_eq_left short]
        simp only [ite_eq_left short, agree]
        have sp := (LoopRegs.ofFront dispatch.registers).sp.trans loop.regs.stack
        exact ⟨front, .done _, emptyOwned _ _, ⟨⟨sp, dispatch.memory.symm ▸ loop.frame, keeps⟩,
          pc, by decide, dispatch.memory.symm ▸ loop.capacity⟩, Nat.zero_le _⟩
      · simp only [ite_eq_right short]
        obtain ⟨prepared, prepare, info⟩ := replayDataPrelude entry loop dispatch needs fits present allowed
          (by omega) (by omega)
        let phase := dataTrace p (used + 4)
        have preparedOwned := dataReadyOwned entry (used + 4) (by omega) history
        have digest := (dataDigestWritten p (used + 4)).prepend (front := history)
        have phaseCost : phase.length = 15 := rfl
        by_cases compressed : tag = compressedType
        · simp only [ite_eq_left compressed]
          have zero : tag.toNat = 0 := congrArg UInt8.toNat compressed
          rw [ite_eq_left zero] at info
          obtain ⟨after, path, owns, answer, steps⟩ := replayPackedBody entry info reader block (history ++ phase) digest
          refine ⟨after, prepare.append path, preparedOwned.append owns, answer, ?_⟩
          rw [List.length_append, phaseCost]
          omega
        · simp only [ite_eq_right compressed]
          have raw := tagData (by omega) compressed
          have one : ¬tag.toNat = 0 := by rw [raw]; decide
          rw [ite_eq_right one] at info
          obtain ⟨after, path, owns, answer, steps⟩ := replayRawBody entry info (history ++ phase) digest
          refine ⟨after, prepare.append path, preparedOwned.append owns, answer, ?_⟩
          rw [List.length_append, phaseCost]
          have allowance : 7 * size ≤ size * (7 * start.place.bytes.size + 7 * start.place.length + 44) := by
            rw [Nat.mul_comm 7]
            exact Nat.mul_le_mul_left _ (by omega)
          omega

end Snappy.FrameUncompress.RISCV64
