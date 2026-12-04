import SnappyProofs.UncompressBlock.RISCV64FieldByte
import SnappyProofs.UncompressBlock.RISCV64CopyArithmetic

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterJump)

def copyOneFieldSchedule (place : Placement) (consumed : Nat) : List Event :=
  [scheduled place.code 136, scheduled place.code 140, scheduled place.code 144, scheduled place.code 146,
    scheduled place.code 150, scheduled place.code 152 [⟨.read, addressAt place.source.base consumed, 1⟩],
    scheduled place.code 156, scheduled place.code 158, scheduled place.code 162]

set_option maxHeartbeats 2000000 in
theorem replay_copy_one_field {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 136) (tag : UInt8)
    (tagWord : current.registers.reg 17 = tag.toBitVec.zeroExtend 64)
    (kind : tag.toNat % 4 = 1) (available : consumed < call.place.source.size) :
    ∃ next trace, trace.length = 9 ∧ trace = copyOneFieldSchedule call.place consumed ∧ ScopedPath call.place trace current.machine next.machine ∧
      Position call next (consumed + 1) produced ∧
      next.registers.pc = addressAt call.place.code 244 ∧
      next.registers.reg 6 = BitVec.ofNat 64 (copyTagLen tag.toNat) ∧
      next.registers.reg 28 = BitVec.ofNat 64
        (copyTagHigh tag.toNat + (call.place.input[consumed]'(by rw [entry.inputSize]; exact available)).toNat) := by
  let shr := writeView current 4 6 (current.registers.reg 17 >>> 2)
  have step136 := replay_srli 6 17 2 (offset := 136) ⟨rfl, rfl, rfl, rfl⟩ entry p.machine pc
  have pc140 : shr.registers.pc = addressAt call.place.code 140 := by
    rw [writeView_pc, pc]
    exact address_add _ 136 4
  let mask := writeView shr 4 6 (shr.registers.reg 6 &&& 7#64)
  have step140 := replay_immediate 6 6 7 .ANDI (offset := 140) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := shr) step136.2 pc140
  have pc144 : mask.registers.pc = addressAt call.place.code 144 := by
    rw [writeView_pc, pc140]
    exact address_add _ 140 4
  let sized := writeView mask 2 6 (mask.registers.reg 6 + 4)
  have step144 := replay_addi_compressed 6 4 (offset := 144) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := mask) step140.2 pc144
  have pc146 : sized.registers.pc = addressAt call.place.code 146 := by
    rw [writeView_pc, pc144]
    exact address_add _ 144 2
  let top := writeView sized 4 28 (sized.registers.reg 17 >>> 5)
  have step146 := replay_srli 28 17 5 (offset := 146) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := sized) step144.2 pc146
  have pc150 : top.registers.pc = addressAt call.place.code 150 := by
    rw [writeView_pc, pc146]
    exact address_add _ 146 4
  let high := writeView top 2 28 (top.registers.reg 28 <<< 8)
  have step150 := replay_slli_compressed 28 8 (offset := 150) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := top) step146.2 pc150
  have pc152 : high.registers.pc = addressAt call.place.code 152 := by
    rw [writeView_pc, pc150]
    exact address_add _ 150 2
  have highStable (r : Reg) (six : r ≠ 6) (reg28 : r ≠ 28) :
      high.registers.reg r = current.registers.reg r := by
    rw [writeView_other _ _ _ _ _ reg28, writeView_other _ _ _ _ _ reg28,
      writeView_other _ _ _ _ _ six, writeView_other _ _ _ _ _ six, writeView_other _ _ _ _ _ six]
  have highLive : Live call high := step150.2
  have highPosition : Position call high consumed produced := by
    apply p.same highLive rfl
    intro r keep
    have avoid (scratch : Reg) (notUsed : ¬(scratch = 12 ∨ scratch = 13 ∨ scratch = 14 ∨ scratch = 15 ∨
        scratch = 16 ∨ PreservedRegister scratch)) : r ≠ scratch := by
      intro same
      subst r
      exact notUsed keep
    exact highStable r (avoid 6 (by decide)) (avoid 28 (by decide))
  have pos : consumed + 0 < call.place.source.size := by simpa only [Nat.add_zero] using available
  obtain ⟨load, readPosition, readValue, pc156⟩ :=
    replay_field_byte entry highPosition pc152 0 29 (by decide) ⟨rfl, rfl, rfl, rfl⟩ (by decide) pos
  let byte := call.place.input[consumed]'(by rw [entry.inputSize]; exact available)
  let read := writeView high 4 29 (byte.toBitVec.zeroExtend 64)
  have readPC : read.registers.pc = addressAt call.place.code 156 := pc156
  have readSource : read.registers.reg 12 = addressAt call.place.source.base consumed := readPosition.source
  have moved := replay_addi_compressed 12 1 (offset := 156) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := read) readPosition.machine pc156
  let cursor := writeView read 2 12 (read.registers.reg 12 + 1)
  have pc158 : cursor.registers.pc = addressAt call.place.code 158 := by
    rw [writeView_pc, readPC]
    exact address_add _ 156 2
  let combined := writeView cursor 4 28 (cursor.registers.reg 28 ||| cursor.registers.reg 29)
  have pack := replay_binary 28 28 29 .OR (offset := 158) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := cursor) moved.2 pc158
  have pc162 : combined.registers.pc = addressAt call.place.code 162 := by
    rw [writeView_pc, pc158]
    exact address_add _ 158 4
  have target : combined.registers.pc + (jumpDisplacement 41).signExtend 64 = addressAt call.place.code 244 := by
    rw [pc162]
    exact address_add _ 162 82
  have jump := replay_jump 41 (offset := 162) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := combined) pack.2 pc162 (evenAt entry target (by decide))
  dsimp only at jump
  rw [target] at jump
  let final : View := ⟨afterJump combined.machine combined.registers (addressAt call.place.code 244),
    { combined.registers with pc := addressAt call.place.code 244 }, combined.memory⟩
  have stable (r : Reg) (a : r ≠ 28) (b : r ≠ 12) (c : r ≠ 29) (d : r ≠ 6) :
      final.registers.reg r = current.registers.reg r := by
    change combined.registers.reg r = _
    rw [writeView_other _ _ _ _ _ a, writeView_other _ _ _ _ _ b, writeView_other _ _ _ _ _ c]
    exact highStable r d a
  refine ⟨final, _, rfl, ?_,
    (((((((step136.1.append step140.1).append step144.1).append step146.1).append step150.1).append
      load).append moved.1).append pack.1).append jump.1, ?_, rfl, ?_, ?_⟩
  · have first : observed high.registers (exactSite 152) =
        scheduled call.place.code 152 [⟨.read, addressAt call.place.source.base consumed, 1⟩] := by
      apply scheduled_at pc152
      change ([⟨.read, high.registers.reg 12 + 0#64, 1⟩] : Event) = _
      rw [BitVec.add_zero, highPosition.source]
    change [observed current.registers (exactSite 136), observed shr.registers (exactSite 140),
      observed mask.registers (exactSite 144), observed sized.registers (exactSite 146),
      observed top.registers (exactSite 150), observed high.registers (exactSite 152),
      observed read.registers (exactSite 156), observed cursor.registers (exactSite 158),
      observed combined.registers (exactSite 162)] = _
    rw [scheduled_at (data := []) pc rfl, scheduled_at (data := []) pc140 rfl, scheduled_at (data := []) pc144 rfl,
      scheduled_at (data := []) pc146 rfl, scheduled_at (data := []) pc150 rfl, first,
      scheduled_at (data := []) readPC rfl, scheduled_at (data := []) pc158 rfl, scheduled_at (data := []) pc162 rfl]
    rfl
  · refine ⟨jump.2, by omega, p.outputBound, ?_, ?_, ?_, ?_, ?_, p.initialized, ?_⟩
    · change combined.registers.reg 12 = _
      rw [writeView_other _ _ _ _ _ (by decide), writeView_dest _ _ _ _ (by decide), readSource]
      exact address_add _ consumed 1
    · exact (stable 13 (by decide) (by decide) (by decide) (by decide)).trans p.inputEnd
    · exact (stable 14 (by decide) (by decide) (by decide) (by decide)).trans p.outputBase
    · exact (stable 15 (by decide) (by decide) (by decide) (by decide)).trans p.outputEnd
    · exact (stable 16 (by decide) (by decide) (by decide) (by decide)).trans p.output
    · intro r reserved
      have avoid (scratch : Reg) (notSaved : ¬PreservedRegister scratch) : r ≠ scratch :=
        fun same => notSaved (same ▸ reserved)
      exact (stable r (avoid 28 (by decide)) (avoid 12 (by decide)) (avoid 29 (by decide))
        (avoid 6 (by decide))).trans (p.abi r reserved)
  · change combined.registers.reg 6 = _
    rw [writeView_other _ _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide),
      writeView_other _ _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide),
      writeView_other _ _ _ _ _ (by decide), writeView_dest _ _ _ _ (by decide),
      writeView_dest _ _ _ _ (by decide), writeView_dest _ _ _ _ (by decide), tagWord]
    exact copy_one_count tag kind
  · change combined.registers.reg 28 = _
    rw [writeView_dest _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide),
      writeView_other _ _ _ _ _ (by decide), writeView_dest _ _ _ _ (by decide),
      writeView_dest _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide),
      writeView_other _ _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide), tagWord]
    have byteLoaded : cursor.registers.reg 29 = byte.toBitVec.zeroExtend 64 := by
      rw [writeView_other _ _ _ _ _ (by decide)]
      exact readValue
    rw [byteLoaded]
    exact copy_one_offset tag byte kind

end Snappy.UncompressBlock.RISCV64
