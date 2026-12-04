import SnappyProofs.CompressBlock.ARM64MatchEncoding
import SnappyProofs.CompressBlock.ARM64OutputExtents

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- Source positions, output bytes and live register context at the
common continuation after one hardware match has been emitted. -/
structure MatchWritten (base : Addr) (before after : State) (length : Nat) : Prop where
  runs : Within base before after (31 + 10 * (before.readReg64 .x4).toNat)
  nextPC : after.pc = base + 464#64
  running : after.status = .Running
  minLength : 4 ≤ length
  matchEnd : (after.readReg64 .x10).toNat = (before.readReg64 .x10).toNat + length
  endFits : (after.readReg64 .x10).toNat ≤ (before.readReg64 .x4).toNat
  context : ProbeFrame (before.writeReg64 .x5 (after.readReg64 .x5)) after
  bytes : WriteSpan before.mem after.mem (before.readReg64 .x5)
    (referenceCopies ((before.readReg64 .x10).toNat - (before.readReg64 .x15).toNat) length)
  written : after.readReg64 .x5 = before.readReg64 .x5 +
    BitVec.ofNat 64 (referenceCopies ((before.readReg64 .x10).toNat - (before.readReg64 .x15).toNat) length).length
  matching : ∀ i, (before.readReg64 .x10).toNat ≤ i → i < (after.readReg64 .x10).toNat →
    let input := spanBytes before.mem (before.readReg64 .x3) (before.readReg64 .x4).toNat
    ∀ (h : i < input.length) (h' : i - ((before.readReg64 .x10).toNat - (before.readReg64 .x15).toNat) < input.length),
      input[i] = input[i - ((before.readReg64 .x10).toNat - (before.readReg64 .x15).toNat)]

/-- An actual linked equal-word match finds the matching extent and
writes the exact copy bytes consumed by the reference decoder. -/
theorem write_match {base : Addr} {s : State} {capacity : Nat}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 288#64)
    (earlier : (s.readReg64 .x15).toNat < (s.readReg64 .x10).toNat)
    (within : (s.readReg64 .x10).toNat + 4 ≤ (s.readReg64 .x4).toNat)
    (bound : (s.readReg64 .x4).toNat ≤ 65536)
    (same : s.mem.read32 (s.readReg64 .x3 + s.readReg64 .x10) =
      s.mem.read32 (s.readReg64 .x3 + s.readReg64 .x15))
    (readable : ∀ i < (s.readReg64 .x4).toNat,
      s.mem.canRead (s.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true)
    (out : OutputExtent base s.mem (s.readReg64 .x5) capacity)
    (room : (s.readReg64 .x4).toNat - (s.readReg64 .x10).toNat ≤ capacity) :
    ∃ after length, MatchWritten base s after length := by
  obtain ⟨ready, extra, prepared⟩ := match_encoding loaded running pc earlier within bound same readable
  let count := 4 + extra
  have minCount : 4 ≤ count := Nat.le_add_right 4 extra
  have enough : count ≤ capacity := by
    dsimp [count]
    have endValid := prepared.fits
    rw [prepared.next] at endValid
    omega
  have matchFit : count ≤ (s.readReg64 .x4).toNat := by
    dsimp [count]
    have endValid := prepared.fits
    rw [prepared.next] at endValid
    omega
  have lengthFit : count ≤ 65536 := by
    dsimp [count]
    have endValid := prepared.fits
    rw [prepared.next] at endValid
    omega
  have writeImage : HasImage base ready.mem := by rw [prepared.unchanged]; exact loaded
  have writeOut : OutputExtent base ready.mem (ready.readReg64 .x5) capacity := by
    rw [prepared.unchanged, prepared.probe.cursor]
    exact out
  have ⟨grants, finish⟩ := writeOut.copyAccess (offset := ready.readReg64 .x16) (length := count)
    writeImage minCount enough
  obtain ⟨after, copy, atEnd, live, payload, cursor⟩ := copy_write prepared.running prepared.ready
    prepared.length minCount lengthFit grants finish
  have keepr := copy.emit.frame
  have active : after.readReg64 .x10 = ready.readReg64 .x10 := keepr.saved 10 (by decide)
  have probe := prepared.probe
  have context : ProbeFrame (s.writeReg64 .x5 (after.readReg64 .x5)) after := by
    refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · exact (keepr.saved 1 (by decide)).trans probe.scratch
    · exact (keepr.saved 3 (by decide)).trans probe.source
    · exact (keepr.saved 4 (by decide)).trans probe.length
    · exact (keepr.saved 6 (by decide)).trans probe.shift
    · exact (keepr.saved 8 (by decide)).trans probe.limit
    · exact (keepr.saved 9 (by decide)).trans probe.emitStart
    · exact (keepr.saved 12 (by decide)).trans probe.multiplier
  rw [prepared.unchanged, probe.cursor, prepared.offset] at payload
  rw [probe.cursor, prepared.offset] at cursor
  refine ⟨after, count, ⟨(prepared.runs.append copy.counted).weaken (by omega), atEnd, live, minCount,
    ?_, ?_, context, payload, cursor, ?_⟩⟩
  · rw [active, prepared.next]
  · rw [active]
    exact prepared.fits
  · intro i atLeast beforeEnd
    rw [active] at beforeEnd
    have matching := prepared.matching i atLeast beforeEnd
    simpa only [prepared.offset] using matching

end Snappy.CompressBlock.ARM64
