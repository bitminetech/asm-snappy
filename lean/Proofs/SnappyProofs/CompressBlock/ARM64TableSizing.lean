import SnappyProofs.CompressBlock.ARM64Table
import SnappyProofs.CompressBlock.TableCapacity

namespace Snappy.CompressBlock.ARM64

open Arm64

private theorem readReg64_same {s st : State} (regs : st.regs = s.regs) {index : BitVec 5} :
    st.readReg64 (.gpr index) = s.readReg64 (.gpr index) := by
  simp only [State.readReg64, regs]

/-- A table sizing pass beginning at a power of two stops at the first
adequate power or the 16384-entry cap. -/
theorem table_sizing {base : Addr} {s : State} {level : Nat}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 24#64) (fits : level ≤ 6)
    (entries : (s.readReg64 .x7).toNat = tableCapacity level)
    (shift : (s.readReg64 .x6).toNat = tableShift level) :
    ∃ final chosen, Within base s final (7 * (6 - level) + 4) ∧ final.pc = base + 52#64 ∧
      final.mem = s.mem ∧ final.status = .Running ∧
      level ≤ chosen ∧ chosen ≤ 6 ∧
      (final.readReg64 .x7).toNat = tableCapacity chosen ∧
      (final.readReg64 .x6).toNat = tableShift chosen ∧
      SpanFrame s final ∧
      (chosen = 6 ∨ (s.readReg64 .x4).toNat ≤ tableCapacity chosen) ∧
      (∀ k, level ≤ k → k < chosen → tableCapacity k < (s.readReg64 .x4).toNat) := by
  generalize measure : 6 - level = remaining
  induction remaining using Nat.strongRecOn generalizing s level with
  | _ remaining ih =>
    by_cases sufficient : level = 6 ∨ (s.readReg64 .x4).toNat ≤ tableCapacity level
    · have enough : 16384 ≤ (s.readReg64 .x7).toNat ∨
          (s.readReg64 .x4).toNat ≤ (s.readReg64 .x7).toNat := by
        rcases sufficient with cap | length
        · left
          rw [entries, cap, tableCapacity_cap]
          exact Nat.le_refl _
        · right
          rw [entries]
          exact length
      obtain ⟨st, trace, finalPC, memEq, live, regs⟩ := table_size_exit loaded running pc enough
      have rk7 : st.readReg64 .x7 = s.readReg64 .x7 := readReg64_same regs
      have rk6 : st.readReg64 .x6 = s.readReg64 .x6 := readReg64_same regs
      refine ⟨st, level, trace.weaken (by omega), finalPC, memEq, live, Nat.le_refl _, fits, ?_, ?_,
        SpanFrame.ofRegisters regs, sufficient, ?_⟩
      · rw [rk7, entries]
      · rw [rk6, shift]
      · intro k lower upper
        omega
    · have belowMax : level < 6 := by omega
      have belowLen : (s.readReg64 .x7).toNat < (s.readReg64 .x4).toNat := by omega
      have powerBound : tableCapacity level ≤ 8192 := by
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 + level ≤ 13 by omega)
      have belowCap : (s.readReg64 .x7).toNat < 16384 := by omega
      obtain ⟨st, growing, loopPC, sameMem, live, nextEntries, nextShift, frame⟩ :=
        table_size_grow loaded running pc belowCap belowLen
      have loadedNext : HasImage base st.mem := by rw [sameMem]; exact loaded
      have nextEntriesNat : (st.readReg64 .x7).toNat = tableCapacity (level + 1) := by
        rw [nextEntries, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, entries, tableCapacity_succ]
        omega
      have nextShiftNat : (st.readReg64 .x6).toNat = tableShift (level + 1) := by
        rw [nextShift, BitVec.toNat_sub, shift]
        unfold tableShift
        change (2 ^ 64 - 1 + (24 - level)) % 2 ^ 64 = _
        omega
      obtain ⟨final, chosen, trace, finalPC, memory, liveFinal, lower, bound, bodyEntries, bodyShift,
        bodyFrame, enough, prior⟩ :=
        ih (6 - (level + 1)) (by omega) loadedNext live (loopPC.trans pc)
          (by omega) nextEntriesNat nextShiftNat rfl
      refine ⟨final, chosen, (growing.within.append trace).weaken (by omega), finalPC, memory.trans sameMem,
        liveFinal, by omega, bound, bodyEntries, bodyShift, frame.trans bodyFrame, ?_, ?_⟩
      · simpa only [frame.length] using enough
      · intro k fromStart untilChosen
        by_cases same : k = level
        · subst k
          omega
        · simpa only [frame.length] using prior k (by omega) untilChosen

end Snappy.CompressBlock.ARM64
