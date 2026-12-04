import SnappyProofs.CompressBlock.ARM64MatchSetup
import SnappyProofs.CompressBlock.ARM64MatchLoop
import SnappyProofs.CompressBlock.MatchBytes

namespace Snappy.CompressBlock.ARM64
open Arm64

private theorem four_more (x : Addr) (fits : x.toNat + 4 ≤ 65536) :
    (x + 4).toNat = x.toNat + 4 := by
  rw [BitVec.toNat_add]
  change (x.toNat + 4) % 2 ^ 64 = x.toNat + 4
  apply Nat.mod_eq_of_lt
  omega

structure MatchEncoding (base : Addr) (s final : State) (extra : Nat) : Prop where
  runs : Within base s final (11 + 9 * (s.readReg64 .x4).toNat)
  ready : final.pc = base + 344#64
  running : final.status = .Running
  unchanged : final.mem = s.mem
  probe : ProbeFrame s final
  offset : (final.readReg64 .x16).toNat = (s.readReg64 .x10).toNat - (s.readReg64 .x15).toNat
  length : (final.readReg64 .x17).toNat = 4 + extra
  next : (final.readReg64 .x10).toNat = (s.readReg64 .x10).toNat + (4 + extra)
  fits : (final.readReg64 .x10).toNat ≤ (s.readReg64 .x4).toNat
  matching : ∀ j, (s.readReg64 .x10).toNat ≤ j → j < (final.readReg64 .x10).toNat →
    let input := spanBytes s.mem (s.readReg64 .x3) (s.readReg64 .x4).toNat
    ∀ (h : j < input.length) (h' : j - (final.readReg64 .x16).toNat < input.length),
      input[j] = input[j - (final.readReg64 .x16).toNat]

/-- At a linked match edge, the hardware finds matching bytes and sets
the exact positive backward offset and length for the copy encoder. -/
theorem match_encoding {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 288#64)
    (earlier : (s.readReg64 .x15).toNat < (s.readReg64 .x10).toNat)
    (within : (s.readReg64 .x10).toNat + 4 ≤ (s.readReg64 .x4).toNat)
    (bound : (s.readReg64 .x4).toNat ≤ 65536)
    (same : s.mem.read32 (s.readReg64 .x3 + s.readReg64 .x10) =
      s.mem.read32 (s.readReg64 .x3 + s.readReg64 .x15))
    (readable : ∀ i < (s.readReg64 .x4).toNat,
      s.mem.canRead (s.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true) :
    ∃ final extra, MatchEncoding base s final extra := by
  obtain ⟨seed, prepare, seedPC, seedMem, seedRun, seedStart, seedCurrent, seedPrior, seedCandidate, seedFrame⟩ :=
    extension_setup loaded running pc
  have seedImage : HasImage base seed.mem := by rwa [seedMem]
  have seedPos : (seed.readReg64 .x10).toNat = (s.readReg64 .x10).toNat + 4 := by
    rw [seedCurrent, four_more _ (by omega)]
  have seedEarlier : (seed.readReg64 .x16).toNat = (s.readReg64 .x15).toNat + 4 := by
    rw [seedPrior, four_more _ (by omega)]
  have seedOrder : (seed.readReg64 .x16).toNat < (seed.readReg64 .x10).toNat := by
    rw [seedPos, seedEarlier]
    omega
  have seedFits : (seed.readReg64 .x10).toNat ≤ (seed.readReg64 .x4).toNat := by
    rwa [seedPos, seedFrame.length]
  have seedRead : ∀ i < (seed.readReg64 .x4).toNat,
      seed.mem.canRead (seed.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true := by
    simpa only [seedFrame.length, seedFrame.source, seedMem] using readable
  obtain ⟨matched, extra, extend, endPC, endMem, endRun, nextCur, _, fits, endFrame, extended, _⟩ :=
    extension_loop seedImage seedRun seedPC seedOrder seedFits seedRead
  have endImage : HasImage base matched.mem := by rwa [endMem]
  have endPos : (matched.readReg64 .x10).toNat = (s.readReg64 .x10).toNat + (4 + extra) := by
    rw [nextCur, seedPos, Nat.add_assoc]
  obtain ⟨final, setup, finalPC, finalMem, finalRun, offset, len, finalCur, frame⟩ :=
    copy_setup endImage endRun endPC
  have endFirst : matched.readReg64 .x7 = s.readReg64 .x10 := endFrame.first.trans seedStart
  have endCandidate : matched.readReg64 .x15 = s.readReg64 .x15 := endFrame.candidate.trans seedCandidate
  have finalOffset : (final.readReg64 .x16).toNat = (s.readReg64 .x10).toNat - (s.readReg64 .x15).toNat := by
    rw [offset, endFirst, endCandidate, BitVec.toNat_sub_of_le (Nat.le_of_lt earlier)]
  have finalLength : (final.readReg64 .x17).toNat = 4 + extra := by
    rw [len, endFirst, BitVec.toNat_sub_of_le (by change (s.readReg64 .x10).toNat ≤ (matched.readReg64 .x10).toNat; rw [endPos]; omega), endPos]
    omega
  rw [seedFrame.length] at fits
  refine ⟨final, extra, ⟨(prepare.within.append (extend.append setup.within)).weaken (by have size := seedFrame.length; rw [size]; omega), finalPC, finalRun,
    finalMem.trans (endMem.trans seedMem), (seedFrame.trans endFrame.probe).trans frame,
    finalOffset, finalLength, ?_, ?_, ?_⟩⟩
  · rwa [finalCur]
  · rwa [finalCur]
  · simp only [finalOffset, finalCur, endPos]
    have sameNat : s.mem.read32 (s.readReg64 .x3 + BitVec.ofNat 64 (s.readReg64 .x10).toNat) =
        s.mem.read32 (s.readReg64 .x3 + BitVec.ofNat 64 (s.readReg64 .x15).toNat) := by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using same
    simp only [seedMem, seedFrame.source, seedPos, seedEarlier] at extended
    exact match_bytes earlier (by omega) sameNat extended

end Snappy.CompressBlock.ARM64
