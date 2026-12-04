import SnappyProofs.CompressBlock.RISCV64HeaderWide
import SnappyProofs.CompressBlock.RISCV64OutputBytes
import SnappyProofs.CompressBlock.EthLib

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event containsOffset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)
open EthLib.Networking.Snappy

set_option maxRecDepth 65536
set_option maxHeartbeats 17000000

private theorem plusOffset (base : Addr) (offset width : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 width =
      base + BitVec.ofNat 64 (offset + width) := by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

def literalWidth (length : Nat) : Nat := if length ≤ 60 then 1 else wideWidth (decide (256 < length))

def literalMachineHeader (length : Nat) : List UInt8 :=
  if length ≤ 60 then [UInt8.ofBitVec (shortTag length)]
  else
    let long := decide (256 < length)
    let count := BitVec.ofNat 64 (length - 1)
    [UInt8.ofBitVec ((wideTag long).setWidth 8), UInt8.ofBitVec (count.setWidth 8)] ++
      (if long then [UInt8.ofBitVec ((count >>> 8).setWidth 8)] else [])

theorem literalMachineHeader_width (length : Nat) :
    (literalMachineHeader length).length = literalWidth length := by
  unfold literalMachineHeader literalWidth
  by_cases small : length ≤ 60
  · simp [small]
  · by_cases large : 256 < length <;> simp [small, large, wideWidth]

theorem literalMachineHeader_ref {length : Nat} (positive : 0 < length) (fits : length ≤ 65536) :
    literalMachineHeader length = literalHeader length := by
  by_cases short : length ≤ 60
  · simp only [literalMachineHeader, ite_eq_left short, literalHeader,
      ite_eq_left (by omega : length - 1 < 60), shortTag, Nat.mul_comm 4]
    rfl
  · have large : ¬length - 1 < 60 := by omega
    simp only [literalMachineHeader, ite_eq_right short, literalHeader, ite_eq_right large]
    have low : UInt8.ofBitVec ((BitVec.ofNat 64 (length - 1)).setWidth 8) =
        UInt8.ofNat (length - 1) := by
      apply UInt8.toBitVec_inj.mp
      change (BitVec.ofNat 64 (length - 1)).setWidth 8 = BitVec.ofNat 8 (length - 1)
      exact BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 64) _
    by_cases two : length ≤ 256
    · have small : length - 1 < 2 ^ 8 := by omega
      have medium : ¬256 < length := by omega
      have width : literalLengthBytes (length - 1) = 1 := by simp [literalLengthBytes, small]
      rw [width]
      simp only [decide_eq_false medium, Bool.false_eq_true, ite_false, List.append_nil, wideTag]
      simp only [EthLib.Base.ByteOrder.toLE, Vector.toList_ofFn]
      rw [List.ofFn_succ, List.ofFn_zero]
      simp only [low, Fin.val_zero, Nat.mul_zero, Nat.shiftRight_zero]
      rfl
    · have small : ¬length - 1 < 2 ^ 8 := by omega
      have enough : length - 1 < 2 ^ 16 := by omega
      have big : 256 < length := by omega
      have width : literalLengthBytes (length - 1) = 2 := by simp [literalLengthBytes, small, enough]
      rw [width]
      simp only [decide_eq_true big, ↓reduceIte, wideTag]
      have lanes : (EthLib.Base.ByteOrder.toLE 2 (length - 1)).toList =
          [UInt8.ofNat (length - 1), UInt8.ofNat ((length - 1) >>> 8)] := by
        simp only [EthLib.Base.ByteOrder.toLE, Vector.toList_ofFn]
        apply List.ext_getElem (by simp)
        intro i left right
        have choices : i = 0 ∨ i = 1 := by simp only [List.length_ofFn] at left; omega
        rcases choices with rfl | rfl <;> rfl
      rw [lanes]
      have byte : UInt8.ofBitVec (((BitVec.ofNat 64 (length - 1)) >>> 8).setWidth 8) =
          UInt8.ofNat ((length - 1) >>> 8) := by
        apply UInt8.toBitVec_inj.mp
        apply BitVec.eq_of_toNat_eq
        have count : length - 1 < 2 ^ 64 := by omega
        simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt count, Nat.shiftRight_eq_div_pow]
      simp only [List.cons_append, List.nil_append, low, byte]
      rfl

theorem wideHeaderBytes (m : Memory) (dest : Addr) (length : Nat) (wide : 60 < length) :
    OutputWrites m (wideHeaderMemory m dest (decide (256 < length)) length) dest (literalMachineHeader length) := by
  let n := BitVec.ofNat 64 (length - 1)
  let long := decide (256 < length)
  let tag := UInt8.ofBitVec ((wideTag long).setWidth 8)
  let low := UInt8.ofBitVec (n.setWidth 8)
  let high := UInt8.ofBitVec ((n >>> 8).setWidth 8)
  have first := OutputWrites.one m dest tag
  have second := OutputWrites.one (m.write8 dest tag.toBitVec) (dest + 1#64) low
  have two : OutputWrites m (wideStoreMemory m dest long n) dest [tag, low] :=
    first.append second (by simp)
  have selected : literalMachineHeader length = [tag, low] ++ (if long then [high] else []) := by
    simp only [literalMachineHeader, ite_eq_right (by omega : ¬length ≤ 60)]
    rfl
  rw [selected]
  change OutputWrites _ (wideFinishMemory (wideStoreMemory m dest long n) dest long n) _ _
  have done : OutputWrites (wideStoreMemory m dest long n)
      (wideFinishMemory (wideStoreMemory m dest long n) dest long n)
      (dest + 2#64) (if long then [high] else []) := by
    cases bool : long
    · simpa only [wideFinishMemory, bool, Bool.false_eq_true, ite_false] using
        OutputWrites.empty (wideStoreMemory m dest long n) (dest + 2#64)
    · simpa only [wideFinishMemory, bool, ↓reduceIte] using
        OutputWrites.one (wideStoreMemory m dest long n) (dest + 2#64) high
  apply two.append done
  cases long
  · change 2 + 0 ≤ 2 ^ 64
    decide
  · change 2 + 1 ≤ 2 ^ 64
    decide

def literalHeaderEvents (code : Addr) (loop : LiteralLoop) (length : Nat) (dest : Addr) : List Event :=
  if length ≤ 60 then shortHeaderTrace code loop dest else wideHeaderTrace code loop (decide (256 < length)) dest

structure LiteralHeaderWritten (start : Call) (before after : Cursor start) (loop : LiteralLoop)
    (length : Nat) : Prop where
  ran : Path image start.code (literalHeaderEvents start.code loop length (before.cpu.reg 21))
    before.machine after.machine
  cost : (literalHeaderEvents start.code loop length (before.cpu.reg 21)).length ≤ 14
  pc : after.cpu.pc = start.code + BitVec.ofNat 64 loop.offset
  count : after.cpu.reg 5 = BitVec.ofNat 64 length
  src : after.cpu.reg 6 = before.cpu.reg 9 + before.cpu.reg 24
  dst : after.cpu.reg 21 = before.cpu.reg 21 + BitVec.ofNat 64 (literalWidth length)
  writes : OutputWrites before.memory after.memory (before.cpu.reg 21) (literalHeader length)
  kept : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 21 → after.cpu.reg r = before.cpu.reg r
  owns : ∀ past, OwnsEvents (fun a => Borrowed start a 1) past
    (literalHeaderEvents start.code loop length (before.cpu.reg 21))

/-- Emit the EthLib literal header for each supported width. -/
theorem writeLiteralHeader {start : Call} (entry : Entry image start) (a : Cursor start) (loop : LiteralLoop)
    (length : Nat) (positive : 0 < length) (fits : length ≤ 65536)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 loop.header)
    (interval : a.cpu.reg 25 - a.cpu.reg 24 = BitVec.ofNat 64 length)
    (room : start.targetRegion.contains (a.cpu.reg 21) (literalWidth length)) :
    ∃ after : Cursor start, LiteralHeaderWritten start a after loop length := by
  have reference := literalMachineHeader_ref positive fits
  by_cases short : length ≤ 60
  · have permit : Writable start (a.cpu.reg 21) 1 :=
      .inr (.inr (.inl (by simpa [literalWidth, short] using room)))
    obtain ⟨after, trace, emitted⟩ := emitShortHeader entry a loop length positive short pc interval permit
    refine ⟨after, ⟨?_, ?_, emitted.pc, emitted.remaining, emitted.source, ?_, ?_, emitted.keeps, ?_⟩⟩
    · simpa only [literalHeaderEvents, ite_eq_left short, ← emitted.exactTrace] using emitted.retired
    · rw [literalHeaderEvents, ite_eq_left short, ← emitted.exactTrace, emitted.steps]
      decide
    · simpa [literalWidth, short] using emitted.dest
    · rw [emitted.memory, ← reference, literalMachineHeader, ite_eq_left short]
      exact OutputWrites.one _ _ (UInt8.ofBitVec (shortTag length))
    · intro past
      simpa only [literalHeaderEvents, ite_eq_left short] using ownsShortHeader start loop (a.cpu.reg 21) past
  · have permit : start.targetRegion.contains (a.cpu.reg 21) (wideWidth (decide (256 < length))) := by
      simpa only [literalWidth, ite_eq_right short] using room
    obtain ⟨after, emitted⟩ := emitWideHeader entry a loop length (by omega) fits pc interval permit
    refine ⟨after, ⟨?_, ?_, emitted.pc, emitted.remaining, emitted.source, ?_, ?_, emitted.keeps, ?_⟩⟩
    · simpa only [literalHeaderEvents, ite_eq_right short] using emitted.ran
    · rw [literalHeaderEvents, ite_eq_right short]
      generalize decide (256 < length) = long
      cases long
      · change 13 ≤ 14
        decide
      · change 14 ≤ 14
        decide
    · simpa only [literalWidth, ite_eq_right short] using emitted.dest
    · rw [emitted.memory, ← reference]
      exact wideHeaderBytes _ _ _ (by omega)
    · intro past
      simpa only [literalHeaderEvents, ite_eq_right short] using ownsWideHeader start loop _ (a.cpu.reg 21) past

end Snappy.CompressBlock.RISCV64
