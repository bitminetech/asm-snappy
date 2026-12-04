import SnappyProofs.UncompressBlock.RISCV64CopyWideCheck
import SnappyProofs.UncompressBlock.RISCV64FieldByte

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

inductive CopyLane where
  | secondOfTwo
  | secondOfFour
  | thirdOfFour
  | fourthOfFour

def CopyLane.offset : CopyLane → Nat
  | .secondOfTwo => 188
  | .secondOfFour => 212
  | .thirdOfFour => 222
  | .fourthOfFour => 232

def CopyLane.index : CopyLane → Nat
  | .secondOfTwo | .secondOfFour => 1
  | .thirdOfFour => 2
  | .fourthOfFour => 3

def CopyLane.shift (lane : CopyLane) : BitVec 6 := BitVec.ofNat 6 (8 * lane.index)

private theorem laneEncodings (lane : CopyLane) :
    AtEncoding lane.offset 4 (.LOAD (BitVec.ofNat 12 lane.index, .Regidx 12, .Regidx 30, true, 1)) ∧
    AtEncoding (lane.offset + 4) 2 (.C_SLLI (lane.shift, .Regidx 30)) ∧
    AtEncoding (lane.offset + 6) 4 (.RTYPE (.Regidx 30, .Regidx 28, .Regidx 28, .OR)) := by
  cases lane <;> exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

def copyLaneSchedule (place : Placement) (consumed : Nat) (lane : CopyLane) : List Event :=
  [scheduled place.code lane.offset [⟨.read, addressAt place.source.base (consumed + lane.index), 1⟩],
    scheduled place.code (lane.offset + 4), scheduled place.code (lane.offset + 6)]

theorem replay_copy_lane {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced) (lane : CopyLane)
    (pc : current.registers.pc = addressAt call.place.code lane.offset)
    (available : consumed + lane.index < call.place.source.size) :
    ∃ next trace, trace.length = 3 ∧ trace = copyLaneSchedule call.place consumed lane ∧ ScopedPath call.place trace current.machine next.machine ∧
      Position call next consumed produced ∧
      next.registers.pc = addressAt call.place.code (lane.offset + 10) ∧
      next.registers.reg 6 = current.registers.reg 6 ∧
      next.registers.reg 28 = current.registers.reg 28 |||
        ((call.place.input[consumed + lane.index]'(by rw [entry.inputSize]; exact available)).toBitVec.zeroExtend 64 <<<
          (8 * lane.index)) := by
  let byte := call.place.input[consumed + lane.index]'(by rw [entry.inputSize]; exact available)
  let read := writeView current 4 30 (byte.toBitVec.zeroExtend 64)
  have small : lane.index < 4 := by cases lane <;> decide
  obtain ⟨load, loadedPosition, value, pcShift⟩ :=
    replay_field_byte entry p pc lane.index 30 small (laneEncodings lane).1 (by decide) available
  let shifted := writeView read 2 30 (read.registers.reg 30 <<< lane.shift.toNat)
  have shift := replay_slli_compressed 30 lane.shift (laneEncodings lane).2.1 entry
    (current := read) loadedPosition.machine pcShift
  have pcRead : read.registers.pc = addressAt call.place.code (lane.offset + 4) := pcShift
  have pcOr : shifted.registers.pc = addressAt call.place.code (lane.offset + 6) := by
    rw [writeView_pc, pcRead]
    exact address_add _ (lane.offset + 4) 2
  let combined := writeView shifted 4 28 (shifted.registers.reg 28 ||| shifted.registers.reg 30)
  have merge := replay_binary 28 28 30 .OR (laneEncodings lane).2.2 entry (current := shifted) shift.2 pcOr
  have life : Live call combined := merge.2
  have outside (r : Reg) (not30 : r ≠ 30) (not28 : r ≠ 28) : combined.registers.reg r = current.registers.reg r := by
    rw [writeView_other _ _ _ _ _ not28, writeView_other _ _ _ _ _ not30, writeView_other _ _ _ _ _ not30]
  refine ⟨combined, _, rfl, ?_, (load.append shift.1).append merge.1, ?_, ?_,
    outside 6 (by decide) (by decide), ?_⟩
  · have readEvent := field_event p pc lane.index 30 small (laneEncodings lane).1
    have shiftEvent := scheduled_at (data := []) pcRead (by rw [(laneEncodings lane).2.1.exact]; rfl)
    have mergeEvent := scheduled_at (data := []) pcOr (by rw [(laneEncodings lane).2.2.exact]; rfl)
    rw [readEvent, shiftEvent, mergeEvent]
    rfl
  · apply p.same life rfl
    intro r keep
    have avoid (scratch : Reg) (different : ¬(scratch = 12 ∨ scratch = 13 ∨ scratch = 14 ∨ scratch = 15 ∨
        scratch = 16 ∨ PreservedRegister scratch)) : r ≠ scratch := by
      intro same
      subst r
      exact different keep
    exact outside r (avoid 30 (by decide)) (avoid 28 (by decide))
  · rw [writeView_pc, pcOr]
    exact address_add _ (lane.offset + 6) 4
  · have byteLoaded : read.registers.reg 30 = byte.toBitVec.zeroExtend 64 := value
    have exactShift : lane.shift.toNat = 8 * lane.index := by cases lane <;> decide
    rw [writeView_dest _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide),
      writeView_other _ _ _ _ _ (by decide), writeView_dest _ _ _ _ (by decide), byteLoaded, exactShift]

end Snappy.UncompressBlock.RISCV64
