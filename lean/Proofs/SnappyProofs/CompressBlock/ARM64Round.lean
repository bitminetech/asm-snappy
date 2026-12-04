import SnappyProofs.CompressBlock.ARM64PendingLiteral
import SnappyProofs.CompressBlock.ARM64CopyMatch
import SnappyProofs.CompressBlock.ARM64SpanFrame

namespace Snappy.CompressBlock.ARM64

open Arm64
open SnappyProofs.ARM64Memory

def matchOffset (s : State) : Nat :=
  (s.readReg64 .x10).toNat - (s.readReg64 .x15).toNat

/-- One search hit consumes a pending source interval and the next
confirmed match, while publishing the corresponding element bytes. -/
structure RoundWrites (base : Addr) (s t : State) (length : Nat) : Prop where
  runs : Within base s t (46 + 16 * (s.readReg64 .x4).toNat)
  nextPC : t.pc = base + 464#64
  running : t.status = .Running
  minLength : 4 ≤ length
  matchEnd : (t.readReg64 .x10).toNat = (s.readReg64 .x10).toNat + length
  endFits : (t.readReg64 .x10).toNat ≤ (s.readReg64 .x4).toNat
  context : ProbeFrame (s.writeReg64 .x5 (t.readReg64 .x5)) t
  bytes : WriteSpan s.mem t.mem (s.readReg64 .x5)
    (pendingLiteral s ++ referenceCopies (matchOffset s) length)
  cursor : t.readReg64 .x5 = s.readReg64 .x5 + BitVec.ofNat 64
    (pendingLiteral s ++ referenceCopies (matchOffset s) length).length
  copied : ∀ i, (s.readReg64 .x10).toNat ≤ i → i < (t.readReg64 .x10).toNat →
    let input := spanBytes s.mem (s.readReg64 .x3) (s.readReg64 .x4).toNat
    ∀ (hi : i < input.length) (hp : i - matchOffset s < input.length),
      input[i] = input[i - matchOffset s]

/-- Complete one encoder round from either live search-hit edge,
using only the admitted source/output extents for dynamic accesses. -/
theorem emit_round {base : Addr} {s : State} {capacity : Nat}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : (s.pc = base + 172#64 ∧ (s.readReg64 .x9).toNat < (s.readReg64 .x10).toNat) ∨
      (s.pc = base + 288#64 ∧ s.readReg64 .x9 = s.readReg64 .x10))
    (earlier : (s.readReg64 .x15).toNat < (s.readReg64 .x10).toNat)
    (within : (s.readReg64 .x10).toNat + 4 ≤ (s.readReg64 .x4).toNat)
    (bound : (s.readReg64 .x4).toNat ≤ 65536)
    (same : s.mem.read32 (s.readReg64 .x3 + s.readReg64 .x10) =
      s.mem.read32 (s.readReg64 .x3 + s.readReg64 .x15))
    (readable : ∀ i width, i + width ≤ (s.readReg64 .x4).toNat →
      s.mem.canRead (s.readReg64 .x3 + BitVec.ofNat 64 i) width = true)
    (output : OutputExtent base s.mem (s.readReg64 .x5) capacity)
    (room : (s.readReg64 .x4).toNat - (s.readReg64 .x9).toNat + 3 ≤ capacity)
    (capacityFits : capacity ≤ 2 ^ 64)
    (separate : ∀ i < (s.readReg64 .x4).toNat, ∀ j < capacity,
      s.readReg64 .x3 + BitVec.ofNat 64 i ≠ s.readReg64 .x5 + BitVec.ofNat 64 j) :
    ∃ done length, RoundWrites base s done length := by
  obtain ⟨lit, prepare, ready, live, literal, outCursor, literalLen⟩ :=
    write_pending_literal loaded running pc (by omega) bound readable output (by omega) separate
  have frame := prepare.emit.frame
  have src : lit.readReg64 .x3 = s.readReg64 .x3 := frame.saved 3 (by decide)
  have len : lit.readReg64 .x4 = s.readReg64 .x4 := frame.saved 4 (by decide)
  have start : lit.readReg64 .x10 = s.readReg64 .x10 := frame.saved 10 (by decide)
  have prior : lit.readReg64 .x15 = s.readReg64 .x15 := frame.saved 15 (by decide)
  have literalFit : (pendingLiteral s).length ≤ capacity := by omega
  have code : HasImage base lit.mem := literal.loaded loaded (fun i hi => output.outside i (by omega))
  have actualOut : OutputExtent base lit.mem (lit.readReg64 .x5) (capacity - (pendingLiteral s).length) := by
    rw [outCursor]
    exact output.afterSpan literal literalFit capacityFits
  have atSource (i width : Nat) (fits : i + width ≤ (s.readReg64 .x4).toNat) :
      CellsAgree lit.mem s.mem (s.readReg64 .x3 + BitVec.ofNat 64 i) width := by
    apply literal.agree
    intro j hj k hk
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact separate _ (by omega) _ (by omega)
  have word (i : Addr) (fits : i.toNat + 4 ≤ (s.readReg64 .x4).toNat) :
      lit.mem.read32 (s.readReg64 .x3 + i) = s.mem.read32 (s.readReg64 .x3 + i) := by
    have atByte := atSource i.toNat 4 fits
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at atByte
    exact read32_eq_of_cells _ _ _ atByte
  have actualSame : lit.mem.read32 (lit.readReg64 .x3 + lit.readReg64 .x10) =
      lit.mem.read32 (lit.readReg64 .x3 + lit.readReg64 .x15) := by
    rw [src, start, prior, word _ within, word _ (by omega)]
    exact same
  have actualRead : ∀ i < (lit.readReg64 .x4).toNat,
      lit.mem.canRead (lit.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true := by
    rw [src, len]
    intro i hi
    exact (atSource i 1 (by omega)).canRead.trans (readable i 1 (by omega))
  have ordered : (s.readReg64 .x9).toNat ≤ (s.readReg64 .x10).toNat := by
    rcases pc with ⟨_, positive⟩ | ⟨_, same⟩
    · exact Nat.le_of_lt positive
    · simp [same]
  obtain ⟨done, length, copy⟩ := write_match code live ready (by rwa [start, prior]) (by rwa [start, len])
    (by rwa [len]) actualSame actualRead actualOut (by rw [start, len]; omega)
  have count : (done.readReg64 .x10).toNat = (s.readReg64 .x10).toNat + length := by
    rw [copy.matchEnd, start]
  have last : (done.readReg64 .x10).toNat ≤ (s.readReg64 .x4).toNat := by
    rw [← len]
    exact copy.endFits
  have outBytes := copy.bytes
  rw [outCursor, start, prior] at outBytes
  have outCount := referenceCopies_bounded (matchOffset s) length copy.minLength
  have fit : (pendingLiteral s).length + (referenceCopies (matchOffset s) length).length ≤ 2 ^ 64 := by
    change (pendingLiteral s).length + (referenceCopies (matchOffset s) length).length ≤ _
    omega
  have stateFrame : ProbeFrame (s.writeReg64 .x5 (done.readReg64 .x5)) done := by
    let after := copy.context
    exact ⟨after.scratch.trans (frame.saved 1 (by decide)), after.source.trans src, after.length.trans len,
      rfl, after.shift.trans (frame.saved 6 (by decide)), after.limit.trans (frame.saved 8 (by decide)),
      after.emitStart.trans (frame.saved 9 (by decide)), after.multiplier.trans (frame.saved 12 (by decide))⟩
  refine ⟨done, length, ⟨(prepare.counted.append copy.runs).weaken (by rw [len]; omega), copy.nextPC, copy.running, copy.minLength,
    count, last, stateFrame, literal.append outBytes fit, ?_, ?_⟩⟩
  · rw [copy.written, outCursor, start, prior, List.length_append,
      ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]
    rfl
  · have stable : spanBytes lit.mem (lit.readReg64 .x3) (lit.readReg64 .x4).toNat =
        spanBytes s.mem (s.readReg64 .x3) (s.readReg64 .x4).toNat := by
      rw [src, len]
      apply spanBytes_eq_of_cells
      intro i hi
      exact literal.outside _ (fun j hj => separate i hi j (by omega))
    have proof := copy.matching
    rw [stable, start, prior] at proof
    exact proof

end Snappy.CompressBlock.ARM64
