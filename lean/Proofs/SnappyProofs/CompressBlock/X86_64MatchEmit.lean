import SnappyProofs.CompressBlock.X86_64MatchSetup
import SnappyProofs.CompressBlock.X86_64MatchLoop
import SnappyProofs.CompressBlock.X86_64CopyEmit
import SnappyProofs.UncompressBlock.X86_64Memory

namespace Snappy.CompressBlock.X86_64

open X86

def matchOutputSaved (r : Regs) : Regs :=
  ((((r.set .rax 0).set .rdx 0).set .r10 0).set .r11 0).set .r14 0

private theorem add_four (a : Val) (room : a.toNat + 4 < 2 ^ 64) : (a + 4).toNat = a.toNat + 4 := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt room

private theorem same_four_bytes (m : Mem) (source current candidate : Val)
    (matched : m.readSize .d (source + current) = m.readSize .d (source + candidate))
    (i : Nat) (within : i < 4) :
    m.read (source + current + BitVec.ofNat 64 i) = m.read (source + candidate + BitVec.ofNat 64 i) := by
  have cur := Snappy.UncompressBlock.X86_64.readN_inside m (source + current) 4 i within (by decide)
  have prev := Snappy.UncompressBlock.X86_64.readN_inside m (source + candidate) 4 i within (by decide)
  have bytes := congrArg (fun word : Val => (word >>> (8 * i)).setWidth 8) matched
  exact cur.symm.trans (bytes.trans prev)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- The linked match path extends the checked four-byte run and emits
the pinned copy sequence for exactly that valid backward match. -/
theorem emit_matched_copy {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 311#64) (live : s.ms = none)
    (earlier : s.regs.rdi.toNat < s.regs.r14.toNat)
    (within : s.regs.r14.toNat + 4 ≤ s.regs.r9.toNat) (length : s.regs.r9.toNat ≤ 65536)
    (firstWord : s.mem.readSize .d (s.regs.r8 + s.regs.r14) = s.mem.readSize .d (s.regs.r8 + s.regs.rdi))
    (canon : ∀ i < 864, canonical (base + BitVec.ofNat 64 i) = true)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10
      (3 * copyChunkCount (s.regs.r9.toNat - s.regs.r14.toNat) + 6) (base + BitVec.ofNat 64 i)) :
    ∃ t matched steps trace, Prefix base s t steps trace ∧ steps ≤ 8 * matched + 7 * copyChunkCount matched + 34 ∧
      t.rip = base + 480#64 ∧ t.ms = none ∧
      matchOutputSaved t.regs = matchOutputSaved s.regs ∧
      4 ≤ matched ∧ t.regs.r14.toNat = s.regs.r14.toNat + matched ∧ t.regs.r14.toNat ≤ s.regs.r9.toNat ∧
      (∀ i < matched, sourceByte s (BitVec.ofNat 64 (s.regs.rdi.toNat + i)) =
        sourceByte s (BitVec.ofNat 64 (s.regs.r14.toNat + i))) ∧
      (let bytes := copyOutput (s.regs.r14.toNat - s.regs.rdi.toNat) matched
       t.regs.r10 = s.regs.r10 + BitVec.ofNat 64 bytes.length ∧ WriteSpan s.mem t.mem s.regs.r10 bytes) ∧
      DataTrace (ContainsByte s.regs.r8 s.regs.r9.toNat)
        (ContainsByte s.regs.r10 (copyOutput (s.regs.r14.toNat - s.regs.rdi.toNat) matched).length) trace ∧
      WrittenSpan trace s.regs.r10 (copyOutput (s.regs.r14.toNat - s.regs.rdi.toNat) matched).length := by
  obtain ⟨a, first, setup, aPC, aLive, aMem, aRegs, setupTrace⟩ := start_match_extension image pc live
  have aImage : ImageLoaded base a.mem := by rwa [aMem]
  have aCurrent : a.regs.r14.toNat = s.regs.r14.toNat + 4 := by
    rw [aRegs]
    exact add_four s.regs.r14 (by omega)
  have aPrior : a.regs.rdx.toNat = s.regs.rdi.toNat + 4 := by
    rw [aRegs]
    exact add_four s.regs.rdi (by omega)
  have aLength : a.regs.r9 = s.regs.r9 := by rw [aRegs]; rfl
  have aEarlier : a.regs.rdx.toNat < a.regs.r14.toNat := by rw [aPrior, aCurrent]; omega
  have aWithin : a.regs.r14.toNat ≤ a.regs.r9.toNat := by rwa [aCurrent, aLength]
  obtain ⟨b, extra, second, extension, bPC, bMem, bLive, bFrame, bCurrent, bPrior, bWithin, bEqual, _, extensionTrace⟩ :=
    extend_match aImage aPC aLive (canon _ (by decide)) (canon _ (by decide)) aEarlier aWithin
  have bImage : ImageLoaded base b.mem := by rwa [bMem]
  have bCurrent' : b.regs.r14.toNat = s.regs.r14.toNat + (extra + 4) := by rw [bCurrent, aCurrent]; omega
  rw [aLength] at bWithin
  have bSlot : b.regs.r11 = s.regs.r14 := by
    have h := congrArg Regs.r11 bFrame
    change b.regs.r11 = a.regs.r11 at h
    rw [h, aRegs]
    rfl
  have bCandidate : b.regs.rdi = s.regs.rdi := by
    have h := congrArg Regs.rdi bFrame
    change b.regs.rdi = a.regs.rdi at h
    rw [h, aRegs]
    rfl
  have bDest : b.regs.r10 = s.regs.r10 := by
    have h := congrArg Regs.r10 bFrame
    change b.regs.r10 = a.regs.r10 at h
    rw [h, aRegs]
    rfl
  obtain ⟨c, third, measured, cPC, cLive, cMem, cRegs, measuredTrace⟩ := matched_copy_extent bImage bPC bLive
  have cImage : ImageLoaded base c.mem := by rwa [cMem]
  have cSize : c.regs.rax.toNat = extra + 4 := by
    rw [cRegs]
    change (b.regs.r14 - b.regs.r11).toNat = _
    rw [BitVec.toNat_sub_of_le]
    · rw [bCurrent', bSlot]
      omega
    · rw [BitVec.le_def, bCurrent', bSlot]
      omega
  have cDist : c.regs.r11.toNat = s.regs.r14.toNat - s.regs.rdi.toNat := by
    rw [cRegs]
    change (b.regs.r11 - b.regs.rdi).toNat = _
    rw [bSlot, bCandidate, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  have cDest : c.regs.r10 = s.regs.r10 := by rw [cRegs]; exact bDest
  have cSafe : ∀ i < 864,
      ¬ContainsByte c.regs.r10 (3 * copyChunkCount c.regs.rax.toNat + 6) (base + BitVec.ofNat 64 i) := by
    rw [cDest, cSize]
    have bound : copyChunkCount (extra + 4) ≤ copyChunkCount (s.regs.r9.toNat - s.regs.r14.toNat) := by
      unfold copyChunkCount
      omega
    intro i hi
    rintro ⟨j, hj, hit⟩
    exact disjoint i hi ⟨j, by omega, hit⟩
  obtain ⟨t, emitted, fourth, out, cost, tPC, tLive, tFrame, output, written, copyTrace, coverage⟩ :=
    emit_copy cImage cPC cLive (by rw [cSize]; omega) (canon _ (by decide)) (canon _ (by decide))
      (canon _ (by decide)) (canon _ (by decide)) (canon _ (by decide)) cSafe
  rw [cSize] at cost
  rw [cSize, cDist, cDest, cMem, bMem, aMem] at written
  rw [cSize, cDist, cDest] at output
  have tCursor : t.regs.r14.toNat = s.regs.r14.toNat + (extra + 4) := by
    have h := congrArg Regs.r14 tFrame
    change t.regs.r14 = c.regs.r14 at h
    rw [h, cRegs]
    exact bCurrent'
  refine ⟨t, extra + 4, _, first ++ (second ++ (third ++ fourth)), setup.append (extension.append (measured.append out)),
    ?_, tPC, tLive, ?_, by omega, tCursor, by omega, ?_, ⟨output, written⟩, ?_, ?_⟩
  · split <;> omega
  · let mask := fun r : Regs => (r.set .r11 0).set .r14 0
    have head := congrArg mask tFrame
    change matchOutputSaved t.regs = matchOutputSaved c.regs at head
    rw [cRegs] at head
    have tail := congrArg (fun r : Regs => (r.set .r10 0).set .r11 0) bFrame
    change matchOutputSaved b.regs = matchOutputSaved a.regs at tail
    rw [aRegs] at tail
    exact head.trans tail
  · intro i hi
    by_cases first : i < 4
    · have eq := same_four_bytes s.mem s.regs.r8 s.regs.r14 s.regs.rdi firstWord i first
      unfold sourceByte
      rw [← BitVec.ofNat_add_ofNat, ← BitVec.ofNat_add_ofNat, BitVec.ofNat_toNat, BitVec.ofNat_toNat]
      simpa only [BitVec.setWidth_eq, BitVec.add_assoc] using eq.symm
    · have equal := bEqual (i - 4) (by omega)
      rw [aPrior, aCurrent] at equal
      have p : s.regs.rdi.toNat + 4 + (i - 4) = s.regs.rdi.toNat + i := by omega
      have c : s.regs.r14.toNat + 4 + (i - 4) = s.regs.r14.toNat + i := by omega
      rw [p, c] at equal
      unfold sourceByte at equal ⊢
      rw [aMem, aRegs] at equal
      exact equal
  · rw [aRegs] at extensionTrace
    rw [cDist, cSize, cDest] at copyTrace
    exact (setupTrace.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)).append
      ((extensionTrace.weaken (fun _ inside => inside) (fun _ bad => bad.elim)).append
        ((measuredTrace.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)).append
          (copyTrace.weaken (fun _ bad => bad.elim) (fun _ inside => inside))))
  · rw [cSize, cDist, cDest] at coverage
    exact coverage.prepend.prepend.prepend

end Snappy.CompressBlock.X86_64
