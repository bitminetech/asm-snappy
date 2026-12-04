import SnappyProofs.CompressBlock.RISCV64CopyReference
import SnappyProofs.CompressBlock.RISCV64CopyFinalSelect

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)
open EthLib.Networking.Snappy

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def lastCopyTrace (start : Call) (length distance : Nat) (dest : Addr) : List Event :=
  finalChoiceTrace start.code length ++
    (if length < 12 ∧ distance < 2048 then finalOneTrace start dest else finalTwoTrace start dest)

theorem ownsLastCopy (start : Call) (length distance : Nat) (dest : Addr) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (lastCopyTrace start length distance dest) := by
  unfold lastCopyTrace
  apply OwnsEvents.append (ownsFinalChoice start length past)
  split
  · exact ownsFinalOne start dest _
  · exact ownsFinalTwo start dest _

theorem lastCopyCost (start : Call) (length distance : Nat) (dest : Addr) :
    (lastCopyTrace start length distance dest).length ≤ 15 := by
  unfold lastCopyTrace finalChoiceTrace
  split <;> split <;> first
  | change 12 ≤ 15; decide
  | change 10 ≤ 15; decide
  | change 15 ≤ 15; decide
  | change 13 ≤ 15; decide

structure LastCopy (start : Call) (before after : Cursor start) (length distance : Nat) : Prop where
  ran : Path image start.code (lastCopyTrace start length distance (before.cpu.reg 21)) before.machine after.machine
  pc : after.cpu.pc = start.code + 594#64
  cursor : after.cpu.reg 21 = before.cpu.reg 21 + BitVec.ofNat 64 (copyElement distance length).length
  keeps : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 21 → after.cpu.reg r = before.cpu.reg r
  writes : OutputWrites before.memory after.memory (before.cpu.reg 21) (copyElement distance length)

theorem writeLastCopy {start : Call} (entry : Entry image start) (a : Cursor start)
    (length distance : Nat) (minLength : 4 ≤ length) (lenFits : length ≤ 64) (distFits : distance < 65536)
    (pc : a.cpu.pc = start.code + 520#64) (count : a.cpu.reg 29 = BitVec.ofNat 64 length)
    (offset : a.cpu.reg 28 = BitVec.ofNat 64 distance)
    (room : start.targetRegion.contains (a.cpu.reg 21) (copyElement distance length).length) :
    ∃ after : Cursor start, LastCopy start a after length distance := by
  obtain ⟨b, first, bPC, bKept, bMem⟩ := selectFinalCopy entry a length distance lenFits distFits pc count offset
  have bOut := bKept 21 (by decide)
  have bLen : (b.cpu.reg 29).toNat = length := by
    rw [bKept 29 (by decide), count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have bDist : (b.cpu.reg 28).toNat = distance := by
    rw [bKept 28 (by decide), offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases short : length < 12 ∧ distance < 2048
  · have reference : copyElement distance length = copyOne distance length := by
      rw [copyElement, ite_eq_left ⟨minLength, by omega, short.2⟩]
    have inside : start.targetRegion.contains (b.cpu.reg 21) 2 := by
      rw [bOut]
      rwa [reference, show (copyOne distance length).length = 2 by rfl] at room
    obtain ⟨after, tail, finalPC, cursor, kept, output⟩ := emitFinalOne entry b (by simpa [short] using bPC) inside
    rw [bOut] at tail
    refine ⟨after, ⟨?_, finalPC, ?_, fun r p5 p6 p21 => (kept r p5 p6 p21).trans (bKept r p5), ?_⟩⟩
    · simpa only [lastCopyTrace, ite_eq_left short] using Path.append first tail
    · rwa [reference, show (copyOne distance length).length = 2 by rfl, ← bOut]
    · have exactBytes := finalOneBytes_ref (b.cpu.reg 29) (b.cpu.reg 28) (by omega) (by omega) (by omega)
      rw [bLen, bDist] at exactBytes
      rwa [bMem, bOut, exactBytes, ← reference] at output
  · have reference : copyElement distance length = copyTwo distance length := by
      rw [copyElement, ite_eq_right]
      intro h
      exact short ⟨by omega, h.2.2⟩
    have inside : start.targetRegion.contains (b.cpu.reg 21) 3 := by
      rwa [reference, show (copyTwo distance length).length = 3 by rfl, ← bOut] at room
    obtain ⟨after, tail, finalPC, cursor, kept, output⟩ := emitFinalTwo entry b (by simpa [short] using bPC) inside
    rw [bOut] at tail
    refine ⟨after, ⟨?_, finalPC, ?_, fun r p5 p6 p21 => (kept r p5 p6 p21).trans (bKept r p5), ?_⟩⟩
    · simpa only [lastCopyTrace, ite_eq_right short] using Path.append first tail
    · rwa [reference, show (copyTwo distance length).length = 3 by rfl, ← bOut]
    · have exactBytes := finalTwoBytes_ref (b.cpu.reg 29) (b.cpu.reg 28) (by omega) (by omega)
      rw [bLen, bDist] at exactBytes
      rwa [bMem, bOut, exactBytes, ← reference] at output

end Snappy.CompressBlock.RISCV64
