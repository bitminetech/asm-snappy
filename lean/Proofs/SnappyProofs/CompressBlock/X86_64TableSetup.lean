import SnappyProofs.CompressBlock.X86_64ClearCoverage
import SnappyProofs.CompressBlock.X86_64ClearTable

namespace Snappy.CompressBlock.X86_64

open X86

private def tableLimitState (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .rdx (s.regs.rsi + s.regs.r11 * 2)
    rip := s.rip + 4#64 }

private def copyTableState (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .rax s.regs.rsi
    rip := s.rip + 3#64 }

set_option linter.unusedSimpArgs false in
private theorem tableLimit_eval (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsi, index := some .r11, scale := .s2}, 4⟩ s =
      tableLimitState s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Ea.offset, Scale.toVal, Cpu.setReg,
    Cpu.setRip, Regs.get, Value.writeView, Value.trunc_q, tableLimitState]

set_option linter.unusedSimpArgs false in
private theorem copyTable_eval (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩ s = copyTableState s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Value.writeView,
    Value.trunc_q, copyTableState]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- The selected table size gives the actual end pointer of the
table-clear loop, with no displacement from the scratch base. -/
theorem setup_zero_loop {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 70#64) (live : s.ms = none) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.rip = base + 77#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.rax = s.regs.rsi ∧ t.regs.rdx = s.regs.rsi + s.regs.r11 * 2 ∧
      t.regs.r8 = s.regs.r8 ∧ t.regs.r9 = s.regs.r9 ∧ t.regs.r10 = s.regs.r10 ∧
      t.regs.r11 = s.regs.r11 ∧ t.regs.rcx = s.regs.rcx ∧
      t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = s.regs.rsp ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  let site0 : Site := ⟨70, [0x4a, 0x8d, 0x14, 0x5e], ⟨.lea .q .rdx {base := some .rsi, index := some .r11, scale := .s2}, 4⟩⟩
  let site1 : Site := ⟨74, [0x48, 0x89, 0xf0], ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩⟩
  let start := tableLimitState s
  let finish := copyTableState start
  have i0 : siteAt site0.offset = some site0 := by decide +kernel
  have i1 : siteAt site1.offset = some site1 := by decide +kernel
  have pc1 : start.rip = base + 74#64 := by
    change s.rip + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pc2 : finish.rip = base + 77#64 := by
    change start.rip + 3#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have p0 := prefix_endpoint (s := s) (m := start) (site := site0) i0 image pc
    (by decide) live live (tableLimit_eval s live) (by intro h; cases h)
  have p1 := prefix_endpoint (s := start) (m := finish) (site := site1) i1 image pc1
    (by decide) live live (copyTable_eval start live) (by intro h; cases h)
  exact ⟨finish, _, p0.append p1, pc2, live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (DataTrace.observation (DataTrace.empty _ _)).append (DataTrace.observation (DataTrace.empty _ _))⟩

private theorem capacity_rows (level : Nat) : 8 * (tableCapacity level / 4) = 2 * tableCapacity level := by
  unfold tableCapacity
  rw [show 8 + level = 2 + (6 + level) by omega, Nat.pow_add]
  change 8 * (4 * 2 ^ (6 + level) / 4) = 2 * (4 * 2 ^ (6 + level))
  omega

/-- At any selected table level, the linked initialization clears
the exact table extent and accounts for every instruction retired. -/
theorem setup_and_clear {s : Cpu} {base : Val} {level : Nat}
    (image : ImageLoaded base s.mem) (pc : s.rip = base + 70#64) (live : s.ms = none)
    (target : canonical (base + 77#64) = true) (levelFit : level ≤ 6)
    (entries : s.regs.r11.toNat = tableCapacity level)
    (room : s.regs.rsi.toNat + 2 * tableCapacity level < 2 ^ 64)
    (separate : ClearCodeSeparate base s.regs.rsi (tableCapacity level / 4)) :
    ∃ t trace, Prefix base s t (2 + tableCapacity level) trace ∧
      t.rip = base + 93#64 ∧ t.ms = none ∧ ImageLoaded base t.mem ∧
      t.mem = zeroWords s.mem s.regs.rsi (tableCapacity level / 4) ∧
      t.regs.r8 = s.regs.r8 ∧ t.regs.r9 = s.regs.r9 ∧ t.regs.r10 = s.regs.r10 ∧
      t.regs.r11 = s.regs.r11 ∧ t.regs.rcx = s.regs.rcx ∧
      t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = s.regs.rsp ∧
      DataTrace (fun _ => False) (ContainsByte s.regs.rsi (2 * tableCapacity level)) trace ∧
      (∀ address, ContainsByte s.regs.rsi (2 * tableCapacity level) address → WrittenBytes trace address) := by
  obtain ⟨start, initialTrace, setupPath, beginning, ready, mem, first, limit, src, count, dest, slots, sh, tab, sp, setupTrace⟩ :=
    setup_zero_loop image pc live
  have startImage : ImageLoaded base start.mem := by rwa [mem]
  have sizeCap := tableCapacity_bounds levelFit
  let n := tableCapacity level / 4 - 1
  have rows : n + 1 = tableCapacity level / 4 := by dsimp [n]; omega
  have quantity : 8 * (n + 1) = 2 * tableCapacity level := by rw [rows, capacity_rows]
  have range : start.regs.rdx.toNat = start.regs.rax.toNat + 8 * (n + 1) := by
    rw [first, limit, quantity, BitVec.toNat_add, BitVec.toNat_mul, entries]
    have smallMul : tableCapacity level * 2 < 2 ^ 64 := by omega
    change (s.regs.rsi.toNat + (tableCapacity level * 2 % 2 ^ 64)) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt smallMul, Nat.mul_comm (tableCapacity level) 2, Nat.mod_eq_of_lt room]
  have safe : ClearCodeSeparate base start.regs.rax (n + 1) := by rw [first, rows]; exact separate
  obtain ⟨t, clearedTrace, cleared, after, outImage, outcomeMem, _, _, finalTab, finalSrc,
    finalCount, finalDest, finalSlots, finalShift, finalSP, finished, clearEvents⟩ :=
    clear_table_observed n startImage safe ready beginning target range
  have counted : 2 + 4 * (n + 1) = 2 + tableCapacity level := by omega
  refine ⟨t, _, counted ▸ setupPath.append cleared, finished, after, outImage, ?_, finalSrc.trans src,
    finalCount.trans count, finalDest.trans dest, finalSlots.trans slots, finalShift.trans sh,
    finalTab.trans tab, finalSP.trans sp, ?_, ?_⟩
  · rw [outcomeMem, mem, first, rows]
  · have clearedWithin := clearTrace_bounded base start.regs.rax (n + 1)
    rw [← clearEvents, first, quantity] at clearedWithin
    exact (setupTrace.weaken (fun _ bad => bad) (fun _ bad => bad.elim)).append clearedWithin
  · intro address tableAddress
    have addressAtStart : ContainsByte start.regs.rax (8 * (n + 1)) address := by
      rw [first, quantity]
      exact tableAddress
    have wrote := clearTrace_writes base start.regs.rax (n + 1) addressAtStart
    rw [← clearEvents] at wrote
    exact WrittenBytes.append.mpr (.inr wrote)

end Snappy.CompressBlock.X86_64
