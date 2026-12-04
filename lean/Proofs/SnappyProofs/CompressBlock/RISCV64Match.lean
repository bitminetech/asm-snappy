import SnappyProofs.CompressBlock.RISCV64Extend
import SnappyProofs.CompressBlock.RISCV64MatchStart
import SnappyProofs.CompressBlock.RISCV64ProbeWords

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem leftOfAppend {n k : Nat} {a b : BitVec n} {x y : BitVec k}
    (equal : a ++ x = b ++ y) : a = b := by
  have extracted := congrArg (fun w : BitVec (n + k) => w.extractLsb' k n) equal
  simpa only [BitVec.extractLsb'_append_eq_left] using extracted

private theorem rightOfAppend {n k : Nat} {a b : BitVec n} {x y : BitVec k}
    (equal : a ++ x = b ++ y) : x = y := by
  have extracted := congrArg (fun w : BitVec (n + k) => w.extractLsb' 0 k) equal
  simpa only [BitVec.extractLsb'_append_eq_right] using extracted

theorem equalWindowBytes (start : Call) {position candidate : Nat}
    (equal : wordAt start position = wordAt start candidate) (lane : Nat) (inside : lane < 4) :
    start.memory.read8 (start.source + BitVec.ofNat 64 (candidate + lane)) =
      start.memory.read8 (start.source + BitVec.ofNat 64 (position + lane)) := by
  simp only [wordAt, Arm64.Memory.read32, BitVec.add_zero] at equal
  rw [← BitVec.ofNat_add_ofNat, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, ← BitVec.add_assoc]
  have casesLane : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
  rcases casesLane with rfl | rfl | rfl | rfl
  · simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using (rightOfAppend equal).symm
  · exact (rightOfAppend (leftOfAppend equal)).symm
  · exact (rightOfAppend (leftOfAppend (leftOfAppend equal))).symm
  · exact (leftOfAppend (leftOfAppend (leftOfAppend equal))).symm

def MatchKeeps (r : Reg) : Prop :=
  r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 16 ∧ r ≠ 25 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30

structure Matched (start : Call) (before after : Cursor start) (position candidate length : Nat)
    (trace : List Event) : Prop where
  ran : Path image start.code trace before.machine after.machine
  steps : trace.length ≤ 5 + 9 * (start.input.length - position - 3)
  pc : after.cpu.pc = start.code + 450#64
  advance : 4 ≤ length
  within : position + length ≤ start.input.length
  distance : after.cpu.reg 28 = BitVec.ofNat 64 (position - candidate)
  lengthReg : after.cpu.reg 29 = BitVec.ofNat 64 length
  endReg : after.cpu.reg 25 = BitVec.ofNat 64 (position + length)
  matched : ∀ i < length,
    start.memory.read8 (start.source + BitVec.ofNat 64 (candidate + i)) =
      start.memory.read8 (start.source + BitVec.ofNat 64 (position + i))
  keeps : ∀ r, MatchKeeps r → after.cpu.reg r = before.cpu.reg r
  stable : after.memory = before.memory
  owns : ∀ past, OwnsEvents (fun a => Borrowed start a 1) past trace
  maximal : position + length = start.input.length ∨
    start.memory.read8 (start.source + BitVec.ofNat 64 (candidate + length)) ≠
      start.memory.read8 (start.source + BitVec.ofNat 64 (position + length))
  exactTrace : trace = matchStartTrace start.code ++
    (Snappy.CompressBlock.RISCV64.extensionTrace start (length - 4) (candidate + 4) (position + 4) ++
      matchFinishTrace start.code)

/-- Extend an already compared word, then calculate the copy distance and length. -/
theorem findMatch {start : Call} (entry : Entry image start) (a : Cursor start)
    (position candidate : Nat) (before : candidate < position) (inside : position + 4 ≤ start.input.length)
    (equal : wordAt start position = wordAt start candidate)
    (pc : a.cpu.pc = start.code + 404#64) (source : a.cpu.reg 9 = start.source)
    (span : a.cpu.reg 18 = BitVec.ofNat 64 start.input.length)
    (posReg : a.cpu.reg 25 = BitVec.ofNat 64 position) (candReg : a.cpu.reg 15 = BitVec.ofNat 64 candidate) :
    ∃ after : Cursor start, ∃ length trace, Matched start a after position candidate length trace := by
  obtain ⟨b, p0, bPC, original, active, prior, bKeep, bMem⟩ := startMatch entry a pc
  have initial : MatchPosition start b (candidate + 4) (position + 4) := by
    refine ⟨bPC, (bKeep 9 (by decide) (by decide) (by decide)).trans source,
      (bKeep 18 (by decide) (by decide) (by decide)).trans span, ?_, ?_⟩
    · rw [prior, candReg]
      exact BitVec.ofNat_add_ofNat _ _
    · rw [active, posReg]
      exact BitVec.ofNat_add_ofNat _ _
  obtain ⟨c, extensionTrace, length, ext⟩ := extendFrom entry b (candidate + 4) (position + 4)
    (start.input.length - (position + 4)) (by omega) initial (by omega)
  obtain ⟨after, p2, finalPC, distance, count, finalKeep, finalMem⟩ := finishMatch entry c ext.pc
  let trace := matchStartTrace start.code ++ (extensionTrace ++ matchFinishTrace start.code)
  have ran : Path image start.code trace a.machine after.machine := Path.append p0 (Path.append ext.ran p2)
  have finalPosition : after.cpu.reg 25 = BitVec.ofNat 64 (position + (length + 4)) := by
    rw [finalKeep 25 (by decide) (by decide), ext.cursor]
    congr 1
    omega
  have cOriginal : c.cpu.reg 16 = BitVec.ofNat 64 position := by
    rw [ext.kept 16 (by unfold ExtensionKeeps; decide), original, posReg]
  have cCandidate : c.cpu.reg 15 = BitVec.ofNat 64 candidate := by
    rw [ext.kept 15 (by unfold ExtensionKeeps; decide), bKeep 15 (by decide) (by decide) (by decide), candReg]
  have sourceBound := entry.count
  have final := ext.valid
  refine ⟨after, length + 4, trace, ⟨ran, ?_, finalPC, by omega, by omega, ?_, ?_, finalPosition, ?_,
    ?_, finalMem.trans (ext.memory.trans bMem), ?_, ?_, ?_⟩⟩
  · have cost := ext.bound
    simp only [trace, List.length_append, matchStartTrace, matchFinishTrace, List.length_cons, List.length_nil]
    omega
  · rw [distance, cOriginal, cCandidate]
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
  · rw [count, ext.cursor, cOriginal, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
    congr 1
    omega
  · intro i fit
    by_cases first : i < 4
    · exact equalWindowBytes start equal i first
    · have extended := ext.matched (i - 4) (by omega)
      simpa only [show candidate + 4 + (i - 4) = candidate + i by omega,
        show position + 4 + (i - 4) = position + i by omega] using extended
  · intro r keeps
    obtain ⟨p5, p6, p7, p16, p25, p28, p29, p30⟩ := keeps
    exact (finalKeep r p28 p29).trans ((ext.kept r ⟨p5, p6, p7, p25, p30⟩).trans (bKeep r p16 p25 p30))
  · intro past
    apply OwnsEvents.append
    · exact ownsInstructions start.code [(404, 2), (406, 2), (408, 4)] _ _
    · apply OwnsEvents.append (ext.acquired _)
      exact ownsInstructions start.code [(442, 4), (446, 4)] _ _

  · simpa only [show position + 4 + length = position + (length + 4) by omega,
      show candidate + 4 + length = candidate + (length + 4) by omega] using ext.maximal
  · unfold trace
    rw [ext.exactTrace, Nat.add_sub_cancel]

end Snappy.CompressBlock.RISCV64
