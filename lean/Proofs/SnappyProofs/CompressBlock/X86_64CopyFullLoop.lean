import SnappyProofs.CompressBlock.X86_64CopyFullStep

namespace Snappy.CompressBlock.X86_64

open X86

def fullCopyMemory (m : Mem) (out dist : Val) : Nat → Mem
  | 0 => m
  | n + 1 => fullCopyMemory (copyTwoMemory m out (-2) dist) (out + 3) dist n

theorem fullCopy_frame (m : Mem) (out dist loc : Val) (chunks : Nat)
    (disjoint : ¬ContainsByte out (3 * chunks) loc) :
    (fullCopyMemory m out dist chunks).read loc = m.read loc := by
  induction chunks generalizing m out with
  | zero => rfl
  | succ n ih =>
    rw [fullCopyMemory]
    have remaining : ¬ContainsByte (out + 3) (3 * n) loc := by
      rintro ⟨j, hj, eq⟩
      apply disjoint
      refine ⟨3 + j, by omega, ?_⟩
      change loc = out + BitVec.ofNat 64 3 + BitVec.ofNat 64 j at eq
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at eq
      exact eq
    rw [ih _ _ remaining]
    apply copyTwo_frame
    rintro ⟨j, hj, eq⟩
    exact disjoint ⟨j, by omega, eq⟩

private theorem full_endpoint (r : Regs) (count : Nat) :
    let moved := (r.set .r10 (r.r10 + 3)).set .rax (r.rax - 64)
    (moved.set .r10 (moved.r10 + BitVec.ofNat 64 (3 * count))).set .rax
       (moved.rax - BitVec.ofNat 64 (64 * count)) =
    (r.set .r10 (r.r10 + BitVec.ofNat 64 (3 * (count + 1)))).set .rax
       (r.rax - BitVec.ofNat 64 (64 * (count + 1))) := by
  dsimp only
  have dest : r.r10 + 3#64 + BitVec.ofNat 64 (3 * count) =
      r.r10 + BitVec.ofNat 64 (3 * (count + 1)) := by
    change r.r10 + BitVec.ofNat 64 3 + BitVec.ofNat 64 (3 * count) = _
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2
    omega
  have left : r.rax - 64#64 - BitVec.ofNat 64 (64 * count) =
      r.rax - BitVec.ofNat 64 (64 * (count + 1)) := by
    have fold : BitVec.ofNat 64 (64 * (count + 1)) = 64#64 + BitVec.ofNat 64 (64 * count) := by
      change _ = BitVec.ofNat 64 64 + BitVec.ofNat 64 (64 * count)
      rw [BitVec.ofNat_add_ofNat]
      congr 1
      omega
    rw [fold]
    bv_omega
  simp only [Regs.set]
  change { (r.set .r10 (r.r10 + 3)).set .rax (r.rax - 64) with
    rax := r.rax - 64#64 - BitVec.ofNat 64 (64 * count),
    r10 := r.r10 + 3#64 + BitVec.ofNat 64 (3 * count) } = _
  rw [dest, left]
  rfl

/-- The linked compressor emits as many full 64-byte chunks as possible
while retaining at least four bytes for the final copy tag. -/
theorem emit_full_chunks {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 355#64) (live : s.ms = none) (nonempty : 4 ≤ s.regs.rax.toNat)
    (canonicalRemainder : canonical (base + 380#64) = true)
    (canonicalLoop : canonical (base + 355#64) = true)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 (3 * ((s.regs.rax.toNat - 4) / 64))
      (base + BitVec.ofNat 64 i)) :
    let chunks := (s.regs.rax.toNat - 4) / 64
    ∃ t trace, Prefix base s t (7 * chunks + 2) trace ∧ t.rip = base + 380#64 ∧ t.ms = none ∧
      t.regs = (s.regs.set .r10 (s.regs.r10 + BitVec.ofNat 64 (3 * chunks))).set .rax
        (s.regs.rax - BitVec.ofNat 64 (64 * chunks)) ∧
      4 ≤ t.regs.rax.toNat ∧ t.regs.rax.toNat < 68 ∧
      t.mem = fullCopyMemory s.mem s.regs.r10 s.regs.r11 chunks ∧
      DataTrace (fun _ => False) (ContainsByte s.regs.r10 (3 * chunks)) trace ∧
      WrittenSpan trace s.regs.r10 (3 * chunks) := by
  dsimp only
  generalize chunksEq : (s.regs.rax.toNat - 4) / 64 = chunks
  induction chunks generalizing s with
  | zero =>
    have short : s.regs.rax.toNat < 68 := by omega
    obtain ⟨t, trace, ran, tLive, tMem, tRegs, tPC, guardTrace⟩ := copy_full_chunk_guard image pc live canonicalRemainder
    rw [ite_eq_left short] at tPC
    refine ⟨t, trace, ran, tPC, tLive, ?_, ?_, ?_, tMem, guardTrace.weaken (fun _ bad => bad) (fun _ bad => bad.elim), WrittenSpan.zero _ _⟩
    · rw [tRegs]
      change s.regs = (s.regs.set .r10 (s.regs.r10 + 0#64)).set .rax (s.regs.rax - 0#64)
      rw [BitVec.add_zero, BitVec.sub_zero]
      rfl
    · rwa [tRegs]
    · rwa [tRegs]
  | succ n ih =>
    have enough : 68 ≤ s.regs.rax.toNat := by omega
    have firstSafe : ∀ i < 864, ¬ContainsByte s.regs.r10 3 (base + BitVec.ofNat 64 i) := by
      intro i hi
      rintro ⟨j, hj, eq⟩
      exact disjoint i hi ⟨j, by omega, eq⟩
    obtain ⟨a, aTrace, emitted, aPC, aLive, aRegs, aMem, firstTrace, firstCoverage⟩ :=
      emit_full_chunk image pc live enough canonicalRemainder canonicalLoop firstSafe
    have aLength : a.regs.rax.toNat = s.regs.rax.toNat - 64 := by
      rw [aRegs]
      change (s.regs.rax - 64#64).toNat = _
      rw [BitVec.toNat_sub_of_le]
      · rfl
      · rw [BitVec.le_def]
        change 64 ≤ s.regs.rax.toNat
        omega
    have further : (a.regs.rax.toNat - 4) / 64 = n := by rw [aLength]; omega
    have aEnough : 4 ≤ a.regs.rax.toNat := by rw [aLength]; omega
    have aImage : ImageLoaded base a.mem := by
      rw [aMem]
      exact image_after_copy2 image firstSafe
    have nextSafe : ∀ i < 864, ¬ContainsByte a.regs.r10 (3 * ((a.regs.rax.toNat - 4) / 64))
        (base + BitVec.ofNat 64 i) := by
      rw [further, aRegs]
      change ∀ i < 864, ¬ContainsByte (s.regs.r10 + 3#64) (3 * n) (base + BitVec.ofNat 64 i)
      intro i hi
      rintro ⟨j, hj, hit⟩
      apply disjoint i hi
      refine ⟨3 + j, by omega, ?_⟩
      change _ = s.regs.r10 + BitVec.ofNat 64 3 + BitVec.ofNat 64 j at hit
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at hit
      exact hit
    obtain ⟨t, tTrace, later, tPC, tLive, tRegs, min, max, tMem, laterTrace, laterCoverage⟩ :=
      ih aImage aPC aLive aEnough nextSafe further
    refine ⟨t, aTrace ++ tTrace, ?_, tPC, tLive, ?_, min, max, ?_, ?_, ?_⟩
    · rw [show 7 * (n + 1) + 2 = 7 + (7 * n + 2) by omega]
      exact emitted.append later
    · rw [tRegs, aRegs]
      exact full_endpoint s.regs n
    · rw [tMem, aRegs, aMem]
      rfl
    · rw [aRegs] at laterTrace
      change DataTrace (fun _ => False) (ContainsByte (s.regs.r10 + BitVec.ofNat 64 3) (3 * n)) tTrace at laterTrace
      exact (firstTrace.weaken (fun _ bad => bad) (fun _ hit => hit.widen (by omega))).append
        (laterTrace.weaken (fun _ bad => bad) (fun _ hit => hit.shiftInto (by omega)))
    · rw [aRegs] at laterCoverage
      have covered := firstCoverage.append laterCoverage
      rwa [show 3 + 3 * n = 3 * (n + 1) by omega] at covered

end Snappy.CompressBlock.X86_64
