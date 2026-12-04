import SnappyProofs.CompressBlock.X86_64WordCopy
import SnappyProofs.CompressBlock.X86_64CopyMemory

namespace Snappy.CompressBlock.X86_64

open X86

private theorem addOffset (base : Val) (i j : Nat) :
    base + BitVec.ofNat 64 i + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

private theorem copyWords_effect (m : Mem) (src dst : Val) (words : Nat)
    (isolated : DisjointSpans src dst (8 * words)) (fits : 8 * words ≤ 2 ^ 64) :
    CopyEffect m (copyWords m src dst words) src dst (8 * words) := by
  induction words generalizing m src dst with
  | zero => exact ⟨by intro i hi; omega, fun _ _ => rfl⟩
  | succ words ih =>
    have suffix : DisjointSpans (src + 8#64) (dst + 8#64) (8 * words) := by
      intro i hi j hj
      change src + BitVec.ofNat 64 8 + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 8 + BitVec.ofNat 64 j
      rw [addOffset, addOffset]
      exact isolated (8 + i) (by omega) (8 + j) (by omega)
    have front := CopyEffect.word m src dst
    have rest := ih (m.writeSize .q dst (m.readSize .q src)) (src + 8#64) (dst + 8#64) suffix (by omega)
    have count : 8 + 8 * words = 8 * (words + 1) := by omega
    have ready : DisjointSpans src dst (8 + 8 * words) := by simpa only [count] using isolated
    have bounded : 8 + 8 * words ≤ 2 ^ 64 := by omega
    have combined := front.append rest ready bounded
    rw [count] at combined
    exact combined

/-- A fetched literal payload copies its original source bytes to the
destination, advances both pointers, and preserves the memory outside
its destination. This includes the qword loop and the byte tail. -/
theorem copy_payload {base : Val} {offset : Nat} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 offset)
    (words : WordLinked offset) (bytes : TailLinked (offset + 26)) (within : offset + 49 ≤ 864)
    (wordLoop : canonical (base + BitVec.ofNat 64 offset) = true)
    (byteLoop : canonical (base + BitVec.ofNat 64 (offset + 26)) = true)
    (afterLoop : canonical (base + BitVec.ofNat 64 (offset + 49)) = true)
    (disjoint : DisjointSpans s.regs.rdx s.regs.r10 s.regs.rax.toNat)
    (writeSafe : ∀ i < s.regs.rax.toNat, ∀ codeOff < 864,
      base + BitVec.ofNat 64 codeOff ≠ s.regs.r10 + BitVec.ofNat 64 i) :
    ∃ final trace steps, Prefix base s final steps trace ∧ steps ≤ 8 * s.regs.rax.toNat + 4 ∧
      final.ms = none ∧ ImageLoaded base final.mem ∧
      final.rip = base + BitVec.ofNat 64 (offset + 49) ∧ final.regs.rax = 0 ∧
      final.regs.rdx = s.regs.rdx + BitVec.ofNat 64 s.regs.rax.toNat ∧
      final.regs.r10 = s.regs.r10 + BitVec.ofNat 64 s.regs.rax.toNat ∧
      CopyEffect s.mem final.mem s.regs.rdx s.regs.r10 s.regs.rax.toNat ∧
      payloadSaved final.regs = payloadSaved s.regs ∧
      DataTrace (ContainsByte s.regs.rdx s.regs.rax.toNat) (ContainsByte s.regs.r10 s.regs.rax.toNat) trace ∧
      WrittenSpan trace s.regs.r10 s.regs.rax.toNat := by
  let whole := s.regs.rax.toNat / 8
  let tail := s.regs.rax.toNat % 8
  have partition : 8 * whole + tail = s.regs.rax.toNat := by
    dsimp [whole, tail]
    omega
  have firstSafe : ∀ i < 8 * whole, ∀ codeOff < 864,
      base + BitVec.ofNat 64 codeOff ≠ s.regs.r10 + BitVec.ofNat 64 i :=
    fun i hi => writeSafe i (by omega)
  obtain ⟨mid, wordTrace, wordPath, midLive, midImage, midPC, tailCount, midMem, src, dst, wordSaved, wordData, wordCoverage⟩ :=
    copy_all_words whole words (by omega) image pc live wordLoop byteLoop rfl firstSafe
  have byteSafe : ∀ i < tail, ∀ codeOff < 864, base + BitVec.ofNat 64 codeOff ≠
      mid.regs.r10 + BitVec.ofNat 64 i := by
    intro i hi codeOff hj
    rw [dst, addOffset]
    exact writeSafe (8 * whole + i) (by omega) codeOff hj
  obtain ⟨final, byteTrace, bytePath, finalLive, finalImage, finalPC, noBytes, finalMem, finalSrc, finalDst, tailSaved, tailData, tailCoverage⟩ :=
    copy_tail tail bytes (by omega) midImage midPC midLive byteLoop afterLoop tailCount byteSafe
  have wordApart : DisjointSpans s.regs.rdx s.regs.r10 (8 * whole) :=
    fun i hi j hj => disjoint i (by omega) j (by omega)
  have lenLimit : s.regs.rax.toNat ≤ 2 ^ 64 := Nat.le_of_lt s.regs.rax.isLt
  have wordCopied : CopyEffect s.mem mid.mem s.regs.rdx s.regs.r10 (8 * whole) := by
    rw [midMem]
    exact copyWords_effect _ _ _ _ wordApart (by omega)
  have byteApart : DisjointSpans mid.regs.rdx mid.regs.r10 tail := by
    rw [src, dst]
    intro i hi j hj
    rw [addOffset, addOffset]
    exact disjoint (8 * whole + i) (by omega) (8 * whole + j) (by omega)
  have byteCopied : CopyEffect mid.mem final.mem mid.regs.rdx mid.regs.r10 tail := by
    rw [finalMem]
    exact copyTailBytes_effect _ _ _ _ byteApart (by omega)
  rw [src, dst] at byteCopied
  have combined : CopyEffect s.mem final.mem s.regs.rdx s.regs.r10 (8 * whole + tail) :=
    wordCopied.append byteCopied (by rwa [partition]) (by omega)
  refine ⟨final, _, _, wordPath.append bytePath, by omega, finalLive, finalImage, finalPC, noBytes, ?_, ?_, ?_, tailSaved.trans wordSaved, ?_, ?_⟩
  · rw [finalSrc, src, addOffset, partition]
  · rw [finalDst, dst, addOffset, partition]
  · rwa [partition] at combined
  · rw [src, dst] at tailData
    exact (wordData.weaken (fun _ touch => touch.widen (by omega)) (fun _ touch => touch.widen (by omega))).append
      (tailData.weaken (fun _ touch => touch.shiftInto (Nat.le_of_eq partition))
        (fun _ touch => touch.shiftInto (Nat.le_of_eq partition)))
  · rw [dst] at tailCoverage
    rw [← partition]
    exact wordCoverage.append tailCoverage

end Snappy.CompressBlock.X86_64
