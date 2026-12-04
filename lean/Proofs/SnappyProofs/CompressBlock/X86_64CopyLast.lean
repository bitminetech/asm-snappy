import SnappyProofs.CompressBlock.X86_64CopyTagRef
import SnappyProofs.CompressBlock.X86_64CopyFinalMode

namespace Snappy.CompressBlock.X86_64

open X86 EthLib.Networking.Snappy

def copySaved (r : Regs) : Regs := ((r.set .rax 0).set .rdx 0).set .r10 0

private theorem smallDisjoint {base dst : Val}
    (larger : ∀ i < 864, ¬ContainsByte dst 3 (base + BitVec.ofNat 64 i)) :
    ∀ i < 864, ¬ContainsByte dst 2 (base + BitVec.ofNat 64 i) := by
  intro i hi
  rintro ⟨j, hj, hit⟩
  exact larger i hi ⟨j, by omega, hit⟩

/-- The linked final-copy phase emits exactly the shortest copy element
selected by the pinned EthLib reference. -/
theorem emit_copy_element {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 403#64) (live : s.ms = none)
    (min : 4 ≤ s.regs.rax.toNat) (max : s.regs.rax.toNat ≤ 64)
    (canonicalWide : canonical (base + 457#64) = true) (canonicalDone : canonical (base + 480#64) = true)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 3 (base + BitVec.ofNat 64 i)) :
    let bytes := copyElement s.regs.r11.toNat s.regs.rax.toNat
    ∃ t n trace, Prefix base s t n trace ∧ n ≤ 15 ∧ t.rip = base + 480#64 ∧ t.ms = none ∧
      copySaved t.regs = copySaved s.regs ∧ t.regs.r10 = s.regs.r10 + BitVec.ofNat 64 bytes.length ∧
      WriteSpan s.mem t.mem s.regs.r10 bytes ∧
      DataTrace (fun _ => False) (ContainsByte s.regs.r10 bytes.length) trace ∧
      WrittenSpan trace s.regs.r10 bytes.length := by
  dsimp only
  obtain ⟨a, first, tested, aLive, aMem, aRegs, aPC, firstData⟩ := final_copy_mode image pc live canonicalWide
  have aImage : ImageLoaded base a.mem := by rwa [aMem]
  have aSafe : ∀ i < 864, ¬ContainsByte a.regs.r10 3 (base + BitVec.ofNat 64 i) := by rwa [aRegs]
  have mode : usesCopyOne s ↔
      4 ≤ s.regs.rax.toNat ∧ s.regs.rax.toNat ≤ 11 ∧ s.regs.r11.toNat < copyOneOffsetBound := by
    unfold usesCopyOne copyOneOffsetBound
    omega
  by_cases short : usesCopyOne s
  · rw [ite_eq_left short] at aPC
    obtain ⟨t, second, ran, tPC, tLive, tRegs, tMem, storedTrace, covered⟩ := emit_final_copy_one aImage aPC aLive canonicalDone (smallDisjoint aSafe)
    rw [aMem, aRegs] at tMem
    rw [aRegs] at storedTrace covered
    have narrow := short.2
    have len : s.regs.rax.toNat ≤ 11 := by have under := short.1; omega
    have bytes := copyOneMemory_ref s.mem s.regs.r10 s.regs.r11 s.regs.rax min len narrow
    rw [← tMem] at bytes
    have shape : copyElement s.regs.r11.toNat s.regs.rax.toNat = copyOne s.regs.r11.toNat s.regs.rax.toNat := by
      unfold copyElement
      rw [ite_eq_left (mode.mp short)]
    rw [shape]
    refine ⟨t, _, first ++ second, tested.append ran, ?_, tPC, tLive, ?_, ?_, bytes,
      (firstData.weaken (fun _ bad => bad) (fun _ bad => bad.elim)).append storedTrace, covered.prepend⟩
    · split <;> decide
    · rw [tRegs, aRegs]
      rfl
    · rw [tRegs, aRegs]
      rfl
  · rw [ite_eq_right short] at aPC
    obtain ⟨t, second, ran, tPC, tLive, tRegs, tMem, storedTrace, covered⟩ := emit_final_copy_two aImage aPC aLive aSafe
    rw [aMem, aRegs] at tMem
    rw [aRegs] at storedTrace covered
    have byte : UInt8.ofNat (copyTwoTagVal s.regs.rax).toNat = UInt8.ofNat (copyTwoTag s.regs.rax.toNat) := by
      rw [copyTwoTagVal_ref s.regs.rax min max]
    have bytes := copyTwoMemory_ref s.mem s.regs.r10 (copyTwoTagVal s.regs.rax) s.regs.r11 s.regs.rax.toNat byte
    rw [← tMem] at bytes
    have shape : copyElement s.regs.r11.toNat s.regs.rax.toNat = copyTwo s.regs.r11.toNat s.regs.rax.toNat := by
      unfold copyElement
      rw [ite_eq_right (fun yes => short (mode.mpr yes))]
    rw [shape]
    refine ⟨t, _, first ++ second, tested.append ran, ?_, tPC, tLive, ?_, ?_, bytes,
      (firstData.weaken (fun _ bad => bad) (fun _ bad => bad.elim)).append storedTrace, covered.prepend⟩
    · split <;> decide
    · rw [tRegs, aRegs]
      rfl
    · rw [tRegs, aRegs]
      rfl

end Snappy.CompressBlock.X86_64
