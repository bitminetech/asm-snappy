import SnappyProofs.CompressBlock.X86_64SmallDispatch
import SnappyProofs.CompressBlock.X86_64Literal
import SnappyProofs.CompressBlock.X86_64Empty

namespace Snappy.CompressBlock.X86_64

open X86 EthLib.Networking.Snappy

def smallOutput (s : Cpu) : List UInt8 :=
  if s.regs.r9 = 0 then []
  else literalHeader s.regs.r9.toNat ++ spanBytes s.mem s.regs.r8 s.regs.r9.toNat

theorem smallOutput_length (s : Cpu) (short : s.regs.r9.toNat < 17) :
    (smallOutput s).length ≤ s.regs.r9.toNat + 3 := by
  unfold smallOutput
  split
  · simp
  · rw [List.length_append]
    have positive : 0 < s.regs.r9.toNat := by
      have neq : s.regs.r9 ≠ 0 := by assumption
      apply Nat.pos_of_ne_zero
      intro zero
      exact neq (BitVec.eq_of_toNat_eq zero)
    have cap := literal_header_max positive (by omega : s.regs.r9.toNat ≤ 65536)
    simp only [spanBytes, List.length_ofFn]
    omega

/-- The complete linked short-input body reaches cursor publication
with the empty block or the one literal prescribed by EthLib. -/
theorem emit_small_block {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 28#64) (live : s.ms = none) (short : s.regs.r9.toNat < 17)
    (canonicalCode : ∀ i < 864, canonical (base + BitVec.ofNat 64 i) = true)
    (dataSeparate : ∀ i < s.regs.r9.toNat, ∀ j < s.regs.r9.toNat + 3,
      s.regs.r8 + BitVec.ofNat 64 i ≠ s.regs.r10 + BitVec.ofNat 64 j)
    (codeSeparate : ∀ j < s.regs.r9.toNat + 3, ∀ i < 864,
      base + BitVec.ofNat 64 i ≠ s.regs.r10 + BitVec.ofNat 64 j) :
    ∃ t n trace, Prefix base s t n trace ∧ n ≤ 8 * s.regs.r9.toNat + 23 ∧
      t.rip = base + 840#64 ∧ t.ms = none ∧ ImageLoaded base t.mem ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.r10 = s.regs.r10 + BitVec.ofNat 64 (smallOutput s).length ∧
      WriteSpan s.mem t.mem s.regs.r10 (smallOutput s) ∧
      DataTrace (ContainsByte s.regs.r8 s.regs.r9.toNat) (ContainsByte s.regs.r10 (smallOutput s).length) trace ∧
      WrittenSpan trace s.regs.r10 (smallOutput s).length := by
  by_cases empty : s.regs.r9 = 0
  · obtain ⟨t, trace, skipped, tPC, tLive, tMem, tRegs, noData⟩ :=
      skip_empty_input image pc live empty (canonicalCode _ (by decide)) (canonicalCode _ (by decide))
    have tImage : ImageLoaded base t.mem := by rwa [tMem]
    refine ⟨t, 4, trace, skipped, by omega, tPC, tLive, tImage, ?_, ?_, ?_, noData.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim), ?_⟩
    · rw [tRegs]
    · rw [tRegs, smallOutput, ite_eq_left empty]
      simp
    · rw [tMem, smallOutput, ite_eq_left empty]
      exact WriteSpan.nil _ _
    · rw [smallOutput, ite_eq_left empty]
      exact WrittenSpan.zero _ _
  · obtain ⟨a, first, entered, aPC, aLive, aMem, aRegs, dispatchData⟩ :=
      short_input_dispatch image pc live empty short (canonicalCode _ (by decide))
    have aImage : ImageLoaded base a.mem := by rwa [aMem]
    have positive : 0 < s.regs.r9.toNat := by
      apply Nat.pos_of_ne_zero
      intro zero
      exact empty (BitVec.eq_of_toNat_eq zero)
    have starts : a.regs.r13.toNat < a.regs.r14.toNat := by
      rw [aRegs]
      exact positive
    have count : literalCount a = s.regs.r9.toNat := by
      unfold literalCount
      rw [aRegs]
      simp [Regs.set]
    have source : literalSource a = s.regs.r8 := by
      unfold literalSource
      rw [aRegs]
      change s.regs.r8 + 0#64 = _
      rw [BitVec.add_zero]
    have dataApart : ∀ i < literalCount a, ∀ j < literalCount a + 3,
        literalSource a + BitVec.ofNat 64 i ≠ a.regs.r10 + BitVec.ofNat 64 j := by
      rw [count, source, aRegs]
      exact dataSeparate
    have codeApart : ∀ j < literalCount a + 3, ∀ i < 864,
        base + BitVec.ofNat 64 i ≠ a.regs.r10 + BitVec.ofNat 64 j := by
      rw [count, aRegs]
      exact codeSeparate
    obtain ⟨t, steps, second, emitted, bound, tPC, tLive, tImage, tRegs, tDest, span, literalData, coverage⟩ :=
      emit_literal (offset := 719) (Or.inr (Or.inr rfl)) aImage aPC aLive canonicalCode starts (by rw [count]; omega) dataApart codeApart
    have same : literalOutput a = smallOutput s := by
      unfold literalOutput smallOutput
      rw [count, source, aMem, ite_eq_right empty]
    rw [same, aMem, aRegs] at span
    rw [same, aRegs] at tDest
    rw [count] at bound
    refine ⟨t, 6 + steps, first ++ second, entered.append emitted, by omega, tPC, tLive, tImage, ?_, tDest, span, ?_, ?_⟩
    · have saved : t.regs.rsp = a.regs.rsp := by
        change (payloadSaved t.regs).rsp = (payloadSaved a.regs).rsp
        exact congrArg Regs.rsp tRegs
      rw [saved, aRegs]
      rfl
    · rw [count, source, same, aRegs] at literalData
      exact (dispatchData.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)).append literalData
    · rw [same, aRegs] at coverage
      exact coverage.prepend

end Snappy.CompressBlock.X86_64
