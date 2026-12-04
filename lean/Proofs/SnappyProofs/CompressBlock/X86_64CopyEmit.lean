import SnappyProofs.CompressBlock.X86_64CopyRemainderRef

namespace Snappy.CompressBlock.X86_64

open X86 EthLib.Networking.Snappy

def copyChunkCount (count : Nat) : Nat := (count - 4) / 64

theorem copyElement_max (distance size : Nat) : (copyElement distance size).length ≤ 3 := by
  unfold copyElement
  split <;> simp [copyOne, copyTwo]

theorem copyRemainder_max (distance size : Nat) : (copyRemainderTags distance size).length ≤ 6 := by
  unfold copyRemainderTags
  split
  · have fit := copyElement_max distance size
    omega
  · rw [List.length_append]
    have fit := copyElement_max distance (size - 60)
    change 3 + (copyElement distance (size - 60)).length ≤ 6
    omega

theorem copyOutput_max (distance size : Nat) (lo : 4 ≤ size) :
    (copyOutput distance size).length ≤ 3 * copyChunkCount size + 6 := by
  rw [copyOutput_split distance size lo, List.length_append, fullCopyTags_length]
  have fit := copyRemainder_max distance (size - 64 * copyChunkCount size)
  exact Nat.add_le_add_left fit _

/-- The complete fetched copy emission writes exactly the bytes of
EthLib's emitCopies for the match distance and length. -/
theorem emit_copy {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 355#64) (live : s.ms = none) (min : 4 ≤ s.regs.rax.toNat)
    (canonicalLoop : canonical (base + 355#64) = true) (canonicalRemainder : canonical (base + 380#64) = true)
    (canonicalMode : canonical (base + 403#64) = true)
    (canonicalWide : canonical (base + 457#64) = true) (canonicalDone : canonical (base + 480#64) = true)
    (disjoint : ∀ i < 864,
      ¬ContainsByte s.regs.r10 (3 * copyChunkCount s.regs.rax.toNat + 6) (base + BitVec.ofNat 64 i)) :
    let bytes := copyOutput s.regs.r11.toNat s.regs.rax.toNat
    ∃ t n trace, Prefix base s t n trace ∧ n ≤ 7 * copyChunkCount s.regs.rax.toNat + 23 ∧
      t.rip = base + 480#64 ∧ t.ms = none ∧
      copySaved t.regs = copySaved s.regs ∧ t.regs.r10 = s.regs.r10 + BitVec.ofNat 64 bytes.length ∧
      WriteSpan s.mem t.mem s.regs.r10 bytes ∧
      DataTrace (fun _ => False) (ContainsByte s.regs.r10 bytes.length) trace ∧
      WrittenSpan trace s.regs.r10 bytes.length := by
  dsimp only
  let chunks := copyChunkCount s.regs.rax.toNat
  let fixed := fullCopyTags s.regs.r11.toNat chunks
  have fixedLen : fixed.length = 3 * chunks := fullCopyTags_length _ _
  have firstSafe : ∀ i < 864, ¬ContainsByte s.regs.r10 (3 * chunks) (base + BitVec.ofNat 64 i) := by
    intro i hi
    rintro ⟨j, hj, hit⟩
    exact disjoint i hi ⟨j, by omega, hit⟩
  obtain ⟨a, first, loop, aPC, aLive, aRegs, aMin, aMax, aMem, firstData, firstCovered⟩ :=
    emit_full_chunks image pc live min canonicalRemainder canonicalLoop firstSafe
  have lengthFit := s.regs.rax.isLt
  have countFit : 64 * chunks ≤ s.regs.rax.toNat := by unfold chunks copyChunkCount; omega
  have aLength : a.regs.rax.toNat = s.regs.rax.toNat - 64 * chunks := by
    rw [aRegs]
    change (s.regs.rax - BitVec.ofNat 64 (64 * chunks)).toNat = _
    have val : (BitVec.ofNat 64 (64 * chunks)).toNat = 64 * chunks := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le, val]
    rwa [BitVec.le_def, val]
  have aDist : a.regs.r11 = s.regs.r11 := by rw [aRegs]; rfl
  have aDest : a.regs.r10 = s.regs.r10 + BitVec.ofNat 64 (3 * chunks) := by rw [aRegs]; rfl
  have firstWrite : WriteSpan s.mem a.mem s.regs.r10 fixed := by
    rw [aMem]
    exact fullCopyMemory_span _ _ _ _ (by omega)
  have aImage : ImageLoaded base a.mem := image_after_span image firstWrite (by rwa [fixedLen])
  have aSafe : ∀ i < 864, ¬ContainsByte a.regs.r10 6 (base + BitVec.ofNat 64 i) := by
    intro i hi
    rintro ⟨j, hj, hit⟩
    apply disjoint i hi
    refine ⟨3 * chunks + j, by omega, ?_⟩
    rw [aDest, BitVec.add_assoc, BitVec.ofNat_add_ofNat] at hit
    exact hit
  obtain ⟨t, n, last, continued, cost, tPC, tLive, tSaved, tDest, lastWrite, tailData, tailCovered⟩ :=
    emit_copy_remainder aImage aPC aLive aMin aMax canonicalMode canonicalWide canonicalDone aSafe
  rw [aLength, aDist, aDest, ← fixedLen] at lastWrite
  have combined := firstWrite.append lastWrite (by
    rw [fixedLen]
    have fit := copyRemainder_max s.regs.r11.toNat (s.regs.rax.toNat - 64 * chunks)
    omega)
  have specification := copyOutput_split s.regs.r11.toNat s.regs.rax.toNat min
  change copyOutput s.regs.r11.toNat s.regs.rax.toNat =
    fixed ++ copyRemainderTags s.regs.r11.toNat (s.regs.rax.toNat - 64 * chunks) at specification
  refine ⟨t, _, first ++ last, loop.append continued, by omega, tPC, tLive, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tSaved, aRegs]
    rfl
  · rw [tDest, aDist, aLength, aDest, BitVec.add_assoc, BitVec.ofNat_add_ofNat, specification,
      List.length_append, fixedLen]
  · rwa [specification]
  · rw [aLength, aDist, aDest] at tailData
    rw [specification, List.length_append, fixedLen]
    exact (firstData.weaken (fun _ bad => bad) (fun _ inside => inside.widen (by omega))).append
      (tailData.weaken (fun _ bad => bad) (fun _ inside => inside.shiftInto (Nat.le_refl _)))
  · rw [aLength, aDist, aDest] at tailCovered
    rw [specification, List.length_append, fixedLen]
    exact firstCovered.append tailCovered

end Snappy.CompressBlock.X86_64
