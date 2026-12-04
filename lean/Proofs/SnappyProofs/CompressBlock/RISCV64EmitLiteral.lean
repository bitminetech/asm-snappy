import SnappyProofs.CompressBlock.RISCV64Literal

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event containsOffset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)
open EthLib.Networking.Snappy

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem plusOffset (base : Addr) (offset width : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 width =
      base + BitVec.ofNat 64 (offset + width) := by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

def literalSlice (start : Call) (lo hi : Nat) : List UInt8 := (start.input.drop lo).take (hi - lo)

theorem literalSlice_length (start : Call) {lo hi : Nat} (bounded : hi ≤ start.input.length) :
    (literalSlice start lo hi).length = hi - lo := by
  simp only [literalSlice, List.length_take, List.length_drop]
  omega

theorem headerWidth_eq {length : Nat} (positive : 0 < length) (fits : length ≤ 65536) :
    (literalHeader length).length = literalWidth length := by
  rw [← literalMachineHeader_ref positive fits, literalMachineHeader_width]

def literalRunTrace (start : Call) (loop : LiteralLoop) (lo hi dest : Nat) : List Event :=
  literalHeaderEvents start.code loop (hi - lo) (start.target + BitVec.ofNat 64 dest) ++
    copyRangeEvents start loop (hi - lo) lo (dest + literalWidth (hi - lo))

structure LiteralRun (start : Call) (before after : Cursor start) (loop : LiteralLoop)
    (lo hi dest : Nat) : Prop where
  ran : Path image start.code (literalRunTrace start loop lo hi dest) before.machine after.machine
  cost : (literalRunTrace start loop lo hi dest).length ≤ 15 + 7 * (hi - lo)
  pc : after.cpu.pc = start.code + BitVec.ofNat 64 (loop.offset + 20)
  cursor : after.cpu.reg 21 = start.target + BitVec.ofNat 64 (dest + (literal (literalSlice start lo hi)).length)
  kept : ∀ r, copyPreserved r → after.cpu.reg r = before.cpu.reg r
  written : OutputWrites before.memory after.memory (start.target + BitVec.ofNat 64 dest)
    (literal (literalSlice start lo hi))
  owns : ∀ past, OwnsEvents (fun a => Borrowed start a 1) past (literalRunTrace start loop lo hi dest)

/-- Emit the header and payload of one nonempty input slice from any
of the three linked literal sites, with exact bytes and ordered accesses. -/
theorem emitLiteralSlice {start : Call} (entry : Entry image start) (a : Cursor start) (loop : LiteralLoop)
    (lo hi dest : Nat) (positive : lo < hi) (bounded : hi ≤ start.input.length)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 loop.header)
    (pending : a.cpu.reg 24 = BitVec.ofNat 64 lo) (endReg : a.cpu.reg 25 = BitVec.ofNat 64 hi)
    (source : a.cpu.reg 9 = start.source) (target : a.cpu.reg 21 = start.target + BitVec.ofNat 64 dest)
    (space : dest + (literal (literalSlice start lo hi)).length ≤ start.targetRegion.size) :
    ∃ after : Cursor start, LiteralRun start a after loop lo hi dest := by
  let length := hi - lo
  have bytes : (literalSlice start lo hi).length = length := literalSlice_length _ bounded
  have admitted := entry.count
  have headWidth : (literalHeader length).length = literalWidth length :=
    headerWidth_eq (by omega) (by omega)
  have total : (literal (literalSlice start lo hi)).length = literalWidth length + length := by
    rw [literal, List.length_append, bytes, headWidth]
  rw [total] at space
  have interval : a.cpu.reg 25 - a.cpu.reg 24 = BitVec.ofNat 64 length := by
    rw [endReg, pending]
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
  have room : start.targetRegion.contains (a.cpu.reg 21) (literalWidth length) := by
    rw [target]
    exact containsOffset (entry.regions start.targetRegion (by simp)) (by omega)
      (by
        unfold literalWidth wideWidth
        split
        · decide
        · split <;> decide)
  obtain ⟨b, header⟩ := writeLiteralHeader entry a loop length (by omega) (by omega) pc interval room
  have bInput : b.cpu.reg 6 = start.source + BitVec.ofNat 64 lo := by rw [header.src, source, pending]
  have bOutput : b.cpu.reg 21 = start.target + BitVec.ofNat 64 (dest + literalWidth length) := by
    rw [header.dst, target, plusOffset]
  obtain ⟨after, body, copied⟩ := copyRange entry loop length lo (dest + literalWidth length) b header.pc
    header.count bInput bOutput (by omega) (by omega)
  have hdr := header.ran
  rw [target] at hdr
  have run := copied.retired
  rw [copied.exactTrace] at run
  refine ⟨after, ⟨Path.append hdr run, ?_, copied.pc, ?_, ?_, ?_, ?_⟩⟩
  · have headerCost := header.cost
    simp only [literalRunTrace, List.length_append]
    rw [target] at headerCost
    have payloadCost := copied.budget
    rw [copied.exactTrace] at payloadCost
    change (literalHeaderEvents start.code loop length (start.target + BitVec.ofNat 64 dest)).length +
      (copyRangeEvents start loop length lo (dest + literalWidth length)).length ≤ 15 + 7 * length
    omega
  · rw [copied.outputEnd, total, Nat.add_assoc]
  · intro r keep
    exact (copied.preserved r keep).trans (header.kept r keep.1 keep.2.1 keep.2.2.2)
  · have payload : OutputWrites b.memory after.memory
        (start.target + BitVec.ofNat 64 (dest + literalWidth length)) (literalSlice start lo hi) := by
      constructor
      · intro i value read
        have iFits : i < length := by
          have existsIndex := (List.getElem?_eq_some_iff.mp read).1
          rwa [bytes] at existsIndex
        have inInput : start.input[lo + i]? = some value := by
          unfold literalSlice at read
          rw [List.getElem?_take_of_lt (show i < hi - lo from iFits), List.getElem?_drop] at read
          simpa only [Nat.add_comm] using read
        rw [plusOffset, copied.payload i iFits]
        exact entry.bytes _ _ inInput
      · intro address apart
        apply copied.outside
        intro i hi
        have outside := apart i (by rwa [bytes])
        rwa [plusOffset] at outside
    have putHeader := header.writes
    rw [target] at putHeader
    have putPayload : OutputWrites b.memory after.memory
        (start.target + BitVec.ofNat 64 dest + BitVec.ofNat 64 (literalHeader length).length) (literalSlice start lo hi) := by
      rwa [plusOffset, headWidth]
    have grant := entry.regions start.targetRegion (by simp)
    unfold Snappy.ReadLength.RISCV64.Region.valid at grant
    have fits : (literalHeader length).length + (literalSlice start lo hi).length ≤ 2 ^ 64 := by
      rw [headWidth, bytes]
      omega
    have combined := putHeader.append putPayload fits
    simpa only [literal, bytes] using combined
  · intro past
    have headerOwn := header.owns past
    rw [target] at headerOwn
    exact headerOwn.append (ownsCopyRange entry loop length lo (dest + literalWidth length) (by omega) _)

end Snappy.CompressBlock.RISCV64
