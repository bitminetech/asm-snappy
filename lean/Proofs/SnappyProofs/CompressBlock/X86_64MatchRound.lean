import SnappyProofs.CompressBlock.X86_64MatchPrepare
import SnappyProofs.CompressBlock.X86_64MatchEmit

namespace Snappy.CompressBlock.X86_64

open X86

def copyReserve (bytes : Nat) : Nat := 3 * copyChunkCount bytes + 6

def matchReserve (s : Cpu) : Nat :=
  literalCount s + 3 + copyReserve (s.regs.r9.toNat - s.regs.r14.toNat)

theorem copyReserve_within (bytes : Nat) (positive : 4 ≤ bytes) :
    copyReserve bytes ≤ bytes + 2 := by unfold copyReserve copyChunkCount; omega

structure MatchedWord (s : Cpu) : Prop where
  ordered : s.regs.rdi.toNat < s.regs.r14.toNat
  fits : s.regs.r14.toNat + 4 ≤ s.regs.r9.toNat
  same : s.mem.readSize .d (s.regs.r8 + s.regs.r14) = s.mem.readSize .d (s.regs.r8 + s.regs.rdi)

def matchRoundOutput (s : Cpu) (matched : Nat) : List UInt8 :=
  pendingMatchLiteral s ++ copyOutput (s.regs.r14.toNat - s.regs.rdi.toNat) matched

private theorem saved_r8 {s t : Cpu} (saved : payloadSaved t.regs = payloadSaved s.regs) :
    t.regs.r8 = s.regs.r8 := by
  change (payloadSaved t.regs).r8 = (payloadSaved s.regs).r8
  exact congrArg Regs.r8 saved

private theorem saved_r9 {s t : Cpu} (saved : payloadSaved t.regs = payloadSaved s.regs) :
    t.regs.r9 = s.regs.r9 := by
  change (payloadSaved t.regs).r9 = (payloadSaved s.regs).r9
  exact congrArg Regs.r9 saved

private theorem saved_r14 {s t : Cpu} (saved : payloadSaved t.regs = payloadSaved s.regs) :
    t.regs.r14 = s.regs.r14 := by
  change (payloadSaved t.regs).r14 = (payloadSaved s.regs).r14
  exact congrArg Regs.r14 saved

private theorem saved_rdi {s t : Cpu} (saved : payloadSaved t.regs = payloadSaved s.regs) :
    t.regs.rdi = s.regs.rdi := by
  change (payloadSaved t.regs).rdi = (payloadSaved s.regs).rdi
  exact congrArg Regs.rdi saved

private theorem word_nat (n : Val) : BitVec.ofNat 64 n.toNat = n := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A linked match round fills the pending literal if present, extends
the committed word, and emits the complete EthLib copy sequence. -/
theorem emit_match_round {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (phase : MatchEntry base s) (matchWord : MatchedWord s)
    (length : s.regs.r9.toNat ≤ 65536) (canon : ∀ i < 864, canonical (base + BitVec.ofNat 64 i) = true)
    (sourceSeparate : ∀ i < s.regs.r9.toNat, ∀ j < matchReserve s,
      s.regs.r8 + BitVec.ofNat 64 i ≠ s.regs.r10 + BitVec.ofNat 64 j)
    (codeSeparate : ∀ j < matchReserve s, ∀ i < 864,
      base + BitVec.ofNat 64 i ≠ s.regs.r10 + BitVec.ofNat 64 j) :
    ∃ t matched n trace, Prefix base s t n trace ∧
      n ≤ 8 * literalCount s + 8 * matched + 7 * copyChunkCount matched + 51 ∧
      t.rip = base + 480#64 ∧ t.ms = none ∧ matchOutputSaved t.regs = matchOutputSaved s.regs ∧
      4 ≤ matched ∧ t.regs.r14.toNat = s.regs.r14.toNat + matched ∧ t.regs.r14.toNat ≤ s.regs.r9.toNat ∧
      (∀ i < matched, sourceByte s (BitVec.ofNat 64 (s.regs.rdi.toNat + i)) =
        sourceByte s (BitVec.ofNat 64 (s.regs.r14.toNat + i))) ∧
      t.regs.r10 = s.regs.r10 + BitVec.ofNat 64 (matchRoundOutput s matched).length ∧
      WriteSpan s.mem t.mem s.regs.r10 (matchRoundOutput s matched) ∧
      DataTrace (ContainsByte s.regs.r8 s.regs.r9.toNat)
        (ContainsByte s.regs.r10 (matchRoundOutput s matched).length) trace ∧
      WrittenSpan trace s.regs.r10 (matchRoundOutput s matched).length := by
  have dataFit : literalCount s ≤ 65536 := by
    unfold literalCount
    have inside := matchWord.fits
    omega
  have headMax := pendingMatchLiteral_length dataFit
  have literalSourceAway : ∀ i < literalCount s, ∀ j < literalCount s + 3,
      literalSource s + BitVec.ofNat 64 i ≠ s.regs.r10 + BitVec.ofNat 64 j := by
    intro i hi j hj
    unfold literalSource
    rw [← word_nat s.regs.r13, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    have inputInside : s.regs.r13.toNat + i < s.regs.r9.toNat := by
      unfold literalCount at hi
      have inside := matchWord.fits
      omega
    have outputInside : j < matchReserve s := by unfold matchReserve; omega
    exact sourceSeparate _ inputInside _ outputInside
  have literalCodeAway : ∀ j < literalCount s + 3, ∀ i < 864,
      base + BitVec.ofNat 64 i ≠ s.regs.r10 + BitVec.ofNat 64 j := by
    intro j hj
    apply codeSeparate j
    unfold matchReserve
    omega
  obtain ⟨a, headSteps, first, literalRun, headCost, aPC, aLive, aImage, aSaved, aDest, literalWrites, literalTrace, literalCoverage⟩ :=
    prepare_matched_copy image live phase canon dataFit literalSourceAway literalCodeAway
  have source := saved_r8 aSaved
  have size := saved_r9 aSaved
  have current := saved_r14 aSaved
  have candidate := saved_rdi aSaved
  have memBefore : ∀ i < s.regs.r9.toNat,
      a.mem.read (s.regs.r8 + BitVec.ofNat 64 i) = s.mem.read (s.regs.r8 + BitVec.ofNat 64 i) := by
    intro i hi
    apply literalWrites.outside
    rintro ⟨j, hj, hit⟩
    exact sourceSeparate i hi j (by unfold matchReserve; omega) hit
  have readBefore (atPos : Val) (inside : atPos.toNat + 4 ≤ s.regs.r9.toNat) :
      a.mem.readSize .d (s.regs.r8 + atPos) = s.mem.readSize .d (s.regs.r8 + atPos) := by
    apply Mem.readN_congr
    intro i hi
    rw [← word_nat atPos, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    apply memBefore
    change i < 4 at hi
    omega
  have aMatch : a.mem.readSize .d (a.regs.r8 + a.regs.r14) = a.mem.readSize .d (a.regs.r8 + a.regs.rdi) := by
    rw [source, current, candidate, readBefore _ matchWord.fits, readBefore _ (by
      have smaller := matchWord.ordered
      have larger := matchWord.fits
      omega)]
    exact matchWord.same
  have aLength : a.regs.r9.toNat ≤ 65536 := by rwa [size]
  have aEarlier : a.regs.rdi.toNat < a.regs.r14.toNat := by rw [candidate, current]; exact matchWord.ordered
  have aWithin : a.regs.r14.toNat + 4 ≤ a.regs.r9.toNat := by rw [current, size]; exact matchWord.fits
  have aSafe : ∀ i < 864, ¬ContainsByte a.regs.r10
      (3 * copyChunkCount (a.regs.r9.toNat - a.regs.r14.toNat) + 6) (base + BitVec.ofNat 64 i) := by
    rw [aDest, size, current]
    intro i hi
    rintro ⟨j, hj, hit⟩
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at hit
    exact codeSeparate _ (by unfold matchReserve copyReserve; omega) i hi hit
  obtain ⟨t, matched, tailSteps, second, emitted, steps, tPC, tLive, tSaved, min, tPos, tWithin,
    agree, ⟨tDest, written⟩, copyTrace, copyCoverage⟩ := emit_matched_copy aImage aPC aLive aEarlier aWithin aLength aMatch canon aSafe
  rw [candidate, current] at agree
  rw [size] at tWithin
  rw [current] at tPos
  rw [current, candidate, aDest] at written tDest
  have outFits : (pendingMatchLiteral s).length +
      (copyOutput (s.regs.r14.toNat - s.regs.rdi.toNat) matched).length ≤ 2 ^ 64 := by
    have bound := copyOutput_max (s.regs.r14.toNat - s.regs.rdi.toNat) matched min
    have loose := copyReserve_within matched min
    unfold copyReserve at loose
    omega
  have combined := literalWrites.append written outFits
  refine ⟨t, matched, headSteps + tailSteps, first ++ second, literalRun.append emitted, by omega,
    tPC, tLive, ?_, min, tPos, tWithin, ?_, ?_, combined, ?_, ?_⟩
  · have context := congrArg (fun r : Regs => r.set .r14 0) aSaved
    exact tSaved.trans context
  · intro i hi
    have matching := agree i hi
    have currentInside : s.regs.r14.toNat + i < s.regs.r9.toNat := by omega
    have priorInside : s.regs.rdi.toNat + i < s.regs.r9.toNat := by have earlier := matchWord.ordered; omega
    unfold sourceByte at matching ⊢
    rwa [source, memBefore _ currentInside, memBefore _ priorInside] at matching
  · rw [tDest, matchRoundOutput, List.length_append, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · rw [source, size, current, candidate, aDest] at copyTrace
    unfold matchRoundOutput
    rw [List.length_append]
    apply DataTrace.append
    · apply literalTrace.weaken
      · intro loc touched
        unfold literalSource at touched
        rw [← word_nat s.regs.r13] at touched
        have ordered : s.regs.r13.toNat ≤ s.regs.r14.toNat := by
          cases phase with
          | literal _ less => exact Nat.le_of_lt less
          | adjacent _ same => rw [same]; exact Nat.le_refl _
        exact touched.shiftInto (by unfold literalCount; have fit := matchWord.fits; omega)
      · exact fun _ inside => inside.widen (by omega)
    · exact copyTrace.weaken (fun _ inside => inside) (fun _ inside => inside.shiftInto (Nat.le_refl _))
  · rw [current, candidate, aDest] at copyCoverage
    unfold matchRoundOutput
    rw [List.length_append]
    exact literalCoverage.append copyCoverage

end Snappy.CompressBlock.X86_64
