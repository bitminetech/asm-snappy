import SnappyProofs.CompressBlock.RISCV64OutputRef
import SnappyProofs.CompressBlock.RISCV64RefreshGate

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event pcEven_offset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)
open EthLib.Networking.Snappy

set_option maxRecDepth 65536
set_option maxHeartbeats 17000000

private def suffixPublish : Site := ⟨916, .compressed 0xa0b5, .C_J 54⟩
private theorem publishRow : siteAt suffixPublish.offset = some suffixPublish := rfl

@[simp] private theorem reg_changePC (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc} : CPU).reg r = s.reg r := rfl

def suffixFinishTrace (code : Addr) : List Event := [Snappy.ReadLength.RISCV64.site code 916 2]

private theorem suffixExit {start : Call} (entry : Entry image start) (a : Cursor start)
    (pc : a.cpu.pc = start.code + 916#64) :
    ∃ after : Cursor start, Path image start.code (suffixFinishTrace start.code) a.machine after.machine ∧
      after.cpu.pc = start.code + 1024#64 ∧ (∀ r, after.cpu.reg r = a.cpu.reg r) ∧ after.memory = a.memory := by
  have target : a.cpu.pc + (jumpImmediate 54).signExtend 64 = start.code + 1024#64 := by
    rw [pc]
    change start.code + 916#64 + 108#64 = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (a.cpu.pc + (jumpImmediate 54).signExtend 64) 0 = 0#1 := by
    rw [target]
    have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
    exact pcEven_offset even (by decide)
  obtain ⟨after, retired, finalCPU, finalMem⟩ := a.jump entry publishRow pc 54 ⟨rfl, rfl⟩ aligned
  have event : observed a.cpu suffixPublish = Snappy.ReadLength.RISCV64.site start.code 916 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  have checked : Retirement image start.code (Snappy.ReadLength.RISCV64.site start.code 916 2)
      a.machine after.machine := event ▸ retired
  refine ⟨after, .next checked (.done _), by rw [finalCPU]; exact target, ?_, finalMem⟩
  intro r
  exact (congrArg (fun s : CPU => s.reg r) finalCPU).trans (reg_changePC _ _ _)

def suffixEncoded (start : Call) (emitted : ByteArray) (pending : Nat) : ByteArray :=
  emitLiteral emitted start.input.toByteArray pending start.input.length

def suffixTrace (start : Call) (pending dest : Nat) : List Event :=
  suffixGateTrace start.code ++
     if pending < start.input.length then
       literalRunTrace start .suffix pending start.input.length dest ++ suffixFinishTrace start.code
     else []

def SuffixKeeps (r : Reg) : Prop := r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 21 ∧ r ≠ 25

structure SuffixWritten (start : Call) (before after : Cursor start) (emitted : ByteArray) (pending : Nat) : Prop where
  ran : Path image start.code (suffixTrace start pending emitted.size) before.machine after.machine
  cost : (suffixTrace start pending emitted.size).length ≤ 18 + 7 * (start.input.length - pending)
  pc : after.cpu.pc = start.code + 1024#64
  cursor : after.cpu.reg 21 = start.target + BitVec.ofNat 64 (suffixEncoded start emitted pending).size
  keeps : ∀ r, SuffixKeeps r → after.cpu.reg r = before.cpu.reg r
  writes : OutputWrites before.memory after.memory start.target (suffixEncoded start emitted pending).toList
  correct : SnappyReference.blockElementsEncoding start.input.toByteArray (suffixEncoded start emitted pending)
  tight : (suffixEncoded start emitted pending).size ≤ start.input.length + start.input.length / 15 + 1
  owns : ∀ past, OwnsEvents (fun a => Borrowed start a 1) past (suffixTrace start pending emitted.size)

/-- Write the last pending literal, if any, then reach the actual
cursor publication instruction with the complete EthLib certificate. -/
theorem writeSuffix {start : Call} (entry : Entry image start) (a : Cursor start)
    (emitted : ByteArray) (pending : Nat)
    (pc : a.cpu.pc = start.code + 812#64) (length : a.cpu.reg 18 = BitVec.ofNat 64 start.input.length)
    (pend : a.cpu.reg 24 = BitVec.ofNat 64 pending) (src : a.cpu.reg 9 = start.source)
    (target : a.cpu.reg 21 = start.target + BitVec.ofNat 64 emitted.size)
    (cert : CertifiedPrefix start.input.toByteArray emitted pending)
    (readback : PrefixReadback start a.memory emitted) :
    ∃ after : Cursor start, SuffixWritten start a after emitted pending := by
  have pendingFit : pending ≤ start.input.length := by simpa using cert.inRange
  have limit := entry.count
  have correct : SnappyReference.blockElementsEncoding start.input.toByteArray (suffixEncoded start emitted pending) := by
    have certified := cert.finish (by rw [inputArraySize]; omega)
    simpa only [suffixEncoded, inputArraySize] using certified
  have tight : (suffixEncoded start emitted pending).size ≤ start.input.length + start.input.length / 15 + 1 := by
    have budget := cert.tight
    have tail := literal_overhead_fifteen emitted start.input.toByteArray (lo := pending) (hi := start.input.length)
      (by simp)
    change 15 * (suffixEncoded start emitted pending).size ≤ _ at tail
    omega
  obtain ⟨b, gate, bPC, limitReg, bKeep, bMem⟩ := suffixGate entry a pending pendingFit pc pend length
  have first := ownsSuffixGate start
  by_cases nonempty : pending < start.input.length
  · have ready : b.cpu.pc = start.code + BitVec.ofNat 64 LiteralLoop.suffix.header := by
      simpa only [ite_eq_left nonempty, LiteralLoop.header, LiteralLoop.offset] using bPC
    have budget := finalLiteralRoom cert (Nat.le_refl start.input.length)
    rw [emitLiteralSize (start := start) emitted nonempty (Nat.le_refl _)] at budget
    obtain ⟨c, wrote⟩ := emitLiteralSlice entry b .suffix pending start.input.length emitted.size
      nonempty (Nat.le_refl _) ready ((bKeep 24 (by decide)).trans pend) limitReg
      ((bKeep 9 (by decide)).trans src) ((bKeep 21 (by decide)).trans target) budget
    obtain ⟨after, finish, finalPC, finalKeep, finalMem⟩ := suffixExit entry c wrote.pc
    have exactBytes := toList_emittedLiteral (start := start) emitted nonempty (Nat.le_refl _)
    have priorOutput := readback.asWrites
    have tail := wrote.written
    rw [bMem, ← byteArrayListLength] at tail
    have capacity := entry.regions start.targetRegion (by simp)
    unfold Snappy.ReadLength.RISCV64.Region.valid at capacity
    have whole := priorOutput.append tail (by rw [byteArrayListLength]; omega)
    have memory : OutputWrites a.memory after.memory start.target (suffixEncoded start emitted pending).toList := by
      rw [finalMem, suffixEncoded, exactBytes]
      exact whole
    refine ⟨after, ⟨?_, ?_, finalPC, ?_, ?_, memory, correct, tight, ?_⟩⟩
    · rw [suffixTrace, ite_eq_left nonempty]
      exact Path.append gate (Path.append wrote.ran finish)
    · rw [suffixTrace, ite_eq_left nonempty, List.length_append, List.length_append]
      have bound := wrote.cost
      change 2 + ((literalRunTrace start .suffix pending start.input.length emitted.size).length + 1) ≤ _
      omega
    · rw [finalKeep, wrote.cursor, suffixEncoded, emitLiteralSize emitted nonempty (Nat.le_refl _)]
    · intro r keeps
      obtain ⟨p5, p6, p7, p21, p25⟩ := keeps
      exact (finalKeep r).trans ((wrote.kept r ⟨p5, p6, p7, p21⟩).trans (bKeep r p25))
    · intro past
      rw [suffixTrace, ite_eq_left nonempty]
      exact (first past).append ((wrote.owns _).append (ownsInstructions start.code [(916, 2)] _ _))
  · have same : suffixEncoded start emitted pending = emitted := by rw [suffixEncoded, emitLiteral, ite_eq_right nonempty]
    refine ⟨b, ⟨?_, ?_, by simpa only [ite_eq_right nonempty] using bPC, ?_, ?_, ?_, correct, tight, ?_⟩⟩
    · simpa only [suffixTrace, ite_eq_right nonempty, List.append_nil] using gate
    · rw [suffixTrace, ite_eq_right nonempty, List.append_nil]
      change 2 ≤ _
      omega
    · rw [same, bKeep 21 (by decide), target]
    · intro r kept
      exact bKeep r kept.2.2.2.2
    · rw [same, bMem]
      exact readback.asWrites
    · intro past
      simpa only [suffixTrace, ite_eq_right nonempty, List.append_nil] using first past

end Snappy.CompressBlock.RISCV64
