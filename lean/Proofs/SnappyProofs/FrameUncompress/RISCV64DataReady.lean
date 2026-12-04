import SnappyProofs.Crc32c.RISCV64Call
import SnappyProofs.FrameUncompress.RISCV64DataGate
import SnappyProofs.FrameUncompress.RISCV64Saved

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

def suppliedChecksum (p : Placement) (start : Nat) : Addr :=
  checksumWord p.bytes[start]! p.bytes[start + 1]! p.bytes[start + 2]! p.bytes[start + 3]!

def checksumAnswer (p : Placement) (used : Nat) (bytes : ByteArray) : Except SnappyReference.Refusal ByteArray :=
  if Snappy.Crc32c.RISCV64.maskedOutput bytes = suppliedChecksum p (used + 4) then .ok bytes else .error .checksum

def dataTrace (p : Placement) (payload : Nat) : List Event :=
  checksumWordEvents p payload ++ dataGateTrace p

structure DataReady (start : Invocation) (before after : Cursor start) (payload size : Nat) : Prop where
  pc : after.cpu.pc = start.place.code + BitVec.ofNat 64 (if before.cpu.reg 28 = 0#64 then 256 else 214)
  source : after.cpu.reg 7 = start.place.data + BitVec.ofNat 64 (payload + 4)
  length : after.cpu.reg 30 = BitVec.ofNat 64 (size - 4)
  quota : after.cpu.reg 31 = before.cpu.reg 19 - before.cpu.reg 23
  kept : ∀ r : Reg, r ≠ 5 → r ≠ 7 → r ≠ 29 → r ≠ 30 → r ≠ 31 → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory.write64 (stackSlot start.place 14) (suppliedChecksum start.place payload)

theorem dataReadyReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    {payload size : Nat} (pc : before.cpu.pc = start.place.code + 164#64)
    (pointer : before.cpu.reg 7 = start.place.data + BitVec.ofNat 64 payload)
    (sp : before.cpu.reg 2 = start.place.stack) (length : (before.cpu.reg 24).toNat = size)
    (minSize : 4 ≤ size) (fits : payload + size ≤ start.place.bytes.size) :
    ∃ after : Cursor start, Path start.place.code (dataTrace start.place payload) before.machine after.machine ∧
      DataReady start before after payload size := by
  have enough : payload + 4 ≤ start.place.bytes.size := by omega
  obtain ⟨checksummed, code, next, checksum, keeps, same⟩ := checksumWordReplay entry before enough pc pointer
  have chkSP := (keeps 2 (by decide) (by decide)).trans sp
  obtain ⟨after, gate, ready⟩ := dataGateReplay entry checksummed next chkSP
  have wordEquals : before.cpu.reg 24 = BitVec.ofNat 64 size := by
    apply BitVec.eq_of_toNat_eq
    have limit := (before.cpu.reg 24).isLt
    rw [length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have remain : BitVec.ofNat 64 size - 4#64 = BitVec.ofNat 64 (size - 4) := by
    have words : BitVec.ofNat 64 (size - 4) + 4#64 = BitVec.ofNat 64 size := by
      change BitVec.ofNat 64 (size - 4) + BitVec.ofNat 64 4 = _
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel minSize]
    bv_omega
  refine ⟨after, code.append gate, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [ready.pc, keeps 28 (by decide) (by decide)]
  · rw [ready.payload, keeps 7 (by decide) (by decide), pointer, BitVec.add_assoc, BitVec.ofNat_add]
  · rw [ready.payloadLength, keeps 24 (by decide) (by decide), wordEquals, remain]
  · rw [ready.quota, keeps 19 (by decide) (by decide), keeps 23 (by decide) (by decide)]
  · intro r h5 h7 h29 h30 h31
    exact (ready.registers r h7 h30 h31).trans (keeps r h5 h29)
  · rw [ready.memory, checksum, same]
    unfold suppliedChecksum
    rw [getElem!_pos start.place.bytes payload (by omega), getElem!_pos start.place.bytes (payload + 1) (by omega),
      getElem!_pos start.place.bytes (payload + 2) (by omega), getElem!_pos start.place.bytes (payload + 3) (by omega)]

end Snappy.FrameUncompress.RISCV64
