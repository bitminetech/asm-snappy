import SnappyProofs.CompressBlock.RISCV64LastCopy

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event containsOffset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)
open EthLib.Networking.Snappy

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

private theorem plusOffset (base : Addr) (offset width : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 width =
      base + BitVec.ofNat 64 (offset + width) := by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

private theorem outputFits {start : Call} (entry : Entry image start) :
    start.targetRegion.size ≤ 2 ^ 64 := by
  have valid := entry.regions start.targetRegion (by simp)
  unfold Snappy.ReadLength.RISCV64.Region.valid at valid
  omega

private theorem copyElement_nonempty (distance length : Nat) : 0 < (copyElement distance length).length := by
  unfold copyElement
  split
  · change 0 < 2
    decide
  · change 0 < 3
    decide

private theorem afterGateChunk {start : Call} (entry : Entry image start) (a : Cursor start)
    (gate : CopyGate) (length distance : Nat) (fits : distance < 65536)
    (enough : gate.payload ≤ length)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 (gate.offset + 8)) (count : a.cpu.reg 29 = BitVec.ofNat 64 length)
    (offset : a.cpu.reg 28 = BitVec.ofNat 64 distance) (room : start.targetRegion.contains (a.cpu.reg 21) 3) :
    ∃ after : Cursor start, ChunkWritten start a after gate length ∧
      OutputWrites a.memory after.memory (a.cpu.reg 21) (copyTwo distance gate.payload) := by
  obtain ⟨after, written⟩ := writeChunk entry a gate length enough pc count room
  have bytes := writeTwoBytes a.memory (a.cpu.reg 21) (gate.tag.setWidth 8) (a.cpu.reg 28)
  have ref := chunkBytes_ref gate (a.cpu.reg 28)
  have distanceNat : (a.cpu.reg 28).toNat = distance := by
    rw [offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [distanceNat] at ref
  rw [ref, ← written.memory] at bytes
  exact ⟨after, written, bytes⟩

def remainderTrace (start : Call) (length distance dest : Nat) : List Event :=
  copyGateTrace start.code .split ++
    if 64 < length then
      chunkTrace start .split (start.target + BitVec.ofNat 64 dest) ++
        lastCopyTrace start (length - 60) distance (start.target + BitVec.ofNat 64 (dest + 3))
    else lastCopyTrace start length distance (start.target + BitVec.ofNat 64 dest)

def copiesTrace (start : Call) (distance : Nat) (length dest : Nat) : List Event :=
  copyGateTrace start.code .chunk ++
    if _full : 68 ≤ length then
      chunkTrace start .chunk (start.target + BitVec.ofNat 64 dest) ++
        copiesTrace start distance (length - 64) (dest + 3)
    else remainderTrace start length distance dest
termination_by length
decreasing_by omega

structure CopiesRun (start : Call) (before after : Cursor start) (length distance dest : Nat)
    (trace : List Event) : Prop where
  ran : Path image start.code trace before.machine after.machine
  cost : trace.length ≤ 20 * (length + 1)
  pc : after.cpu.pc = start.code + 594#64
  cursor : after.cpu.reg 21 = start.target + BitVec.ofNat 64 (dest + (copiesBytes distance length).length)
  keeps : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 21 → r ≠ 29 → after.cpu.reg r = before.cpu.reg r
  writes : OutputWrites before.memory after.memory (start.target + BitVec.ofNat 64 dest) (copiesBytes distance length)
  owns : ∀ past, OwnsEvents (fun a => Borrowed start a 1) past trace

private theorem writeRemainder {start : Call} (entry : Entry image start) (a : Cursor start)
    (length distance dest : Nat) (minLength : 4 ≤ length) (lenFits : length < 68) (distFits : distance < 65536)
    (pc : a.cpu.pc = start.code + 486#64) (count : a.cpu.reg 29 = BitVec.ofNat 64 length)
    (offset : a.cpu.reg 28 = BitVec.ofNat 64 distance) (target : a.cpu.reg 21 = start.target + BitVec.ofNat 64 dest)
    (room : dest + (copiesBytes distance length).length ≤ start.targetRegion.size) :
    ∃ after : Cursor start, CopiesRun start a after length distance dest (remainderTrace start length distance dest) := by
  obtain ⟨b, guarded, bPC, kept, bMem⟩ := gateCopy entry a .split length (by omega) pc count
  have bOut := (kept 21 (by decide)).trans target
  have bCount := (kept 29 (by decide)).trans count
  have bDist := (kept 28 (by decide)).trans offset
  have valid := entry.regions start.targetRegion (by simp)
  by_cases splitNeeded : 64 < length
  · have before : b.cpu.pc = start.code + BitVec.ofNat 64 (CopyGate.split.offset + 8) := by
      have taken : ¬length < CopyGate.split.limit := by change ¬length < 65; omega
      simpa only [ite_eq_right taken] using bPC
    have reference := copiesBytes_split distance length splitNeeded lenFits
    have total : (copiesBytes distance length).length = 3 + (copyElement distance (length - 60)).length := by
      rw [reference, List.length_append, copiesBytes_final _ _ (by omega) (by omega)]
      rfl
    have permit : start.targetRegion.contains (b.cpu.reg 21) 3 := by
      rw [bOut]
      exact containsOffset valid (by omega) (by decide)
    obtain ⟨c, first, chunkBytes⟩ := afterGateChunk entry b .split length distance distFits
      (by change 60 ≤ length; omega) before bCount bDist permit
    have cOut : c.cpu.reg 21 = start.target + BitVec.ofNat 64 (dest + 3) := by
      rw [first.output, bOut, plusOffset]
    have cRoom : start.targetRegion.contains (c.cpu.reg 21) (copyElement distance (length - 60)).length := by
      rw [cOut]
      exact containsOffset valid (by omega) (copyElement_nonempty _ _)
    obtain ⟨after, last⟩ := writeLastCopy entry c (length - 60) distance (by omega) (by omega) distFits
      first.pc first.remaining ((first.preserved 28 (by decide) (by decide) (by decide)).trans bDist) cRoom
    have middle := first.ran
    rw [bOut] at middle
    have tail := last.ran
    rw [cOut] at tail
    have firstWrites := chunkBytes
    rw [bMem, bOut] at firstWrites
    have lastWrites := last.writes
    rw [cOut, ← plusOffset] at lastWrites
    have combined := firstWrites.append lastWrites (by
      change 3 + _ ≤ 2 ^ 64
      rw [← total]
      have h := outputFits entry
      omega)
    have output : OutputWrites a.memory after.memory (start.target + BitVec.ofNat 64 dest) (copiesBytes distance length) := by
      rwa [reference, copiesBytes_final _ _ (by omega) (by omega)]
    refine ⟨after, ⟨?_, ?_, last.pc, ?_, ?_, output, ?_⟩⟩
    · rw [remainderTrace, ite_eq_left splitNeeded]
      exact Path.append guarded (Path.append middle tail)
    · rw [remainderTrace, ite_eq_left splitNeeded, List.length_append, List.length_append]
      have cost := lastCopyCost start (length - 60) distance (start.target + BitVec.ofNat 64 (dest + 3))
      change 2 + (7 + (lastCopyTrace start (length - 60) distance (start.target + BitVec.ofNat 64 (dest + 3))).length) ≤ _
      omega
    · rw [last.cursor, cOut, total, plusOffset, Nat.add_assoc]
    · intro r p5 p6 p21 p29
      exact (last.keeps r p5 p6 p21).trans ((first.preserved r p5 p21 p29).trans (kept r p5))
    · intro past
      rw [remainderTrace, ite_eq_left splitNeeded]
      exact (ownsCopyGate start .split past).append
        ((ownsChunk start .split _ _).append (ownsLastCopy start _ _ _ _))
  · have before : b.cpu.pc = start.code + 520#64 := by
      have still : length < CopyGate.split.limit := by change length < 65; omega
      simpa only [ite_eq_left still, CopyGate.target] using bPC
    have reference := copiesBytes_final distance length (by omega) (by omega)
    have permit : start.targetRegion.contains (b.cpu.reg 21) (copyElement distance length).length := by
      rw [bOut]
      rw [reference] at room
      exact containsOffset valid (by omega) (copyElement_nonempty _ _)
    obtain ⟨after, last⟩ := writeLastCopy entry b length distance minLength (by omega) distFits before bCount bDist permit
    have ran := last.ran
    rw [bOut] at ran
    refine ⟨after, ⟨?_, ?_, last.pc, ?_, ?_, ?_, ?_⟩⟩
    · rw [remainderTrace, ite_eq_right splitNeeded]
      exact Path.append guarded ran
    · rw [remainderTrace, ite_eq_right splitNeeded, List.length_append]
      have cost := lastCopyCost start length distance (start.target + BitVec.ofNat 64 dest)
      change 2 + (lastCopyTrace start length distance (start.target + BitVec.ofNat 64 dest)).length ≤ _
      omega
    · rw [last.cursor, bOut, reference, plusOffset]
    · intro r p5 p6 p21 _
      exact (last.keeps r p5 p6 p21).trans (kept r p5)
    · have written := last.writes
      rwa [bMem, bOut, ← reference] at written
    · intro past
      rw [remainderTrace, ite_eq_right splitNeeded]
      exact (ownsCopyGate start .split past).append (ownsLastCopy start _ _ _ _)

/-- Replay the full copy encoder, including all 64-byte iterations,
the optional 60-byte split, and the final encoding selected by the ISA. -/
theorem writeCopies {start : Call} (entry : Entry image start) (a : Cursor start)
    (length distance dest : Nat) (minLength : 4 ≤ length) (lenFits : length ≤ 65536) (distFits : distance < 65536)
    (pc : a.cpu.pc = start.code + 450#64) (count : a.cpu.reg 29 = BitVec.ofNat 64 length)
    (offset : a.cpu.reg 28 = BitVec.ofNat 64 distance) (target : a.cpu.reg 21 = start.target + BitVec.ofNat 64 dest)
    (room : dest + (copiesBytes distance length).length ≤ start.targetRegion.size) :
    ∃ after : Cursor start, CopiesRun start a after length distance dest (copiesTrace start distance length dest) := by
  induction length using Nat.strongRecOn generalizing a dest with
  | _ length ih =>
    obtain ⟨b, guarded, bPC, bKeep, bMem⟩ := gateCopy entry a .chunk length lenFits pc count
    have bOut := (bKeep 21 (by decide)).trans target
    have bCount := (bKeep 29 (by decide)).trans count
    have bDist := (bKeep 28 (by decide)).trans offset
    by_cases full : 68 ≤ length
    · have atChunk : b.cpu.pc = start.code + BitVec.ofNat 64 (CopyGate.chunk.offset + 8) := by
        have taken : ¬length < CopyGate.chunk.limit := by change ¬length < 68; omega
        simpa only [ite_eq_right taken] using bPC
      have reference := copiesBytes_chunk distance length full
      have total : (copiesBytes distance length).length = 3 + (copiesBytes distance (length - 64)).length := by
        rw [reference, List.length_append]
        rfl
      have permit : start.targetRegion.contains (b.cpu.reg 21) 3 := by
        rw [bOut]
        exact containsOffset (entry.regions start.targetRegion (by simp)) (by omega) (by decide)
      obtain ⟨c, first, bytes⟩ := afterGateChunk entry b .chunk length distance distFits
        (by change 64 ≤ length; omega) atChunk bCount bDist permit
      have cOut : c.cpu.reg 21 = start.target + BitVec.ofNat 64 (dest + 3) := by
        rw [first.output, bOut, plusOffset]
      obtain ⟨after, rest⟩ := ih (length - 64) (by omega) c (dest + 3) (by omega) (by omega) first.pc
        first.remaining ((first.preserved 28 (by decide) (by decide) (by decide)).trans bDist) cOut (by omega)
      have firstTrace := first.ran
      rw [bOut] at firstTrace
      rw [bMem, bOut] at bytes
      have tail := rest.writes
      rw [← plusOffset] at tail
      have combined := bytes.append tail (by
        change 3 + _ ≤ 2 ^ 64
        rw [← total]
        have h := outputFits entry
        omega)
      refine ⟨after, ⟨?_, ?_, rest.pc, ?_, ?_, ?_, ?_⟩⟩
      · rw [copiesTrace, dite_eq_left full]
        exact Path.append guarded (Path.append firstTrace rest.ran)
      · rw [copiesTrace, dite_eq_left full, List.length_append, List.length_append]
        have cost := rest.cost
        change 2 + (8 + (copiesTrace start distance (length - 64) (dest + 3)).length) ≤ _
        omega
      · rw [rest.cursor, total, Nat.add_assoc]
      · intro r p5 p6 p21 p29
        exact (rest.keeps r p5 p6 p21 p29).trans ((first.preserved r p5 p21 p29).trans (bKeep r p5))
      · rwa [reference]
      · intro past
        rw [copiesTrace, dite_eq_left full]
        exact (ownsCopyGate start .chunk past).append ((ownsChunk start .chunk _ _).append (rest.owns _))
    · have remainder : b.cpu.pc = start.code + 486#64 := by
        have taken : length < CopyGate.chunk.limit := by change length < 68; omega
        simpa only [ite_eq_left taken, CopyGate.target] using bPC
      obtain ⟨after, rest⟩ := writeRemainder entry b length distance dest minLength (by omega) distFits
        remainder bCount bDist bOut room
      refine ⟨after, ⟨?_, ?_, rest.pc, rest.cursor, ?_, ?_, ?_⟩⟩
      · rw [copiesTrace, dite_eq_right full]
        exact Path.append guarded rest.ran
      · rw [copiesTrace, dite_eq_right full, List.length_append]
        have cost : (remainderTrace start length distance dest).length ≤ 24 := by
          unfold remainderTrace
          split
          · rw [List.length_append, List.length_append]
            have last := lastCopyCost start (length - 60) distance (start.target + BitVec.ofNat 64 (dest + 3))
            change 2 + (7 + (lastCopyTrace start (length - 60) distance (start.target + BitVec.ofNat 64 (dest + 3))).length) ≤ _
            omega
          · rw [List.length_append]
            have last := lastCopyCost start length distance (start.target + BitVec.ofNat 64 dest)
            change 2 + (lastCopyTrace start length distance (start.target + BitVec.ofNat 64 dest)).length ≤ _
            omega
        change 2 + (remainderTrace start length distance dest).length ≤ _
        omega
      · intro r p5 p6 p21 p29
        exact (rest.keeps r p5 p6 p21 p29).trans (bKeep r p5)
      · have wrote := rest.writes
        rwa [bMem] at wrote
      · intro past
        rw [copiesTrace, dite_eq_right full]
        exact (ownsCopyGate start .chunk past).append (rest.owns _)

end Snappy.CompressBlock.RISCV64
