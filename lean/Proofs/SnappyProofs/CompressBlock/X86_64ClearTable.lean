import SnappyProofs.CompressBlock.X86_64DataTrace
import SnappyProofs.CompressBlock.X86_64TableSizing

namespace Snappy.CompressBlock.X86_64

open X86

def clearWord (s : Cpu) : Cpu :=
  { s with
    mem := s.mem.writeSize .q s.regs.rax 0
    rip := s.rip + 7#64 }

def bumpClearCursor (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .rax (s.regs.rax + 8#64)
    flags := Flags.add .q s.regs.rax 8 s.flags
    rip := s.rip + 4#64 }

set_option linter.unusedSimpArgs false in
private theorem clearWord_eval (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rax}) (.imm 0), 7⟩ s = clearWord s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset, Value.trunc_q, clearWord]

set_option linter.unusedSimpArgs false in
private theorem bumpClear_eval (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.imm 8), 4⟩ s = bumpClearCursor s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get,
    Flags.addResult, Value.trunc_q, Value.writeView, bumpClearCursor]

set_option linter.unusedSimpArgs false in
private theorem belowBack_eval (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 2#64 - 16#64) = true) :
    step ⟨.jcc .b (-16), 2⟩ s = tableAt s
      (if s.flags.cf then s.rip + 2#64 - 16#64 else s.rip + 2#64) := by
  have addNeg : s.rip + 2#64 + 18446744073709551600#64 = s.rip + 2#64 - 16#64 := by bv_omega
  cases carry : s.flags.cf <;> simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, carry, Cpu.setRip,
    Cpu.setRipChecked, tableAt, addNeg, target]

/-- All code bytes are disjoint from a table range to be zeroed. -/
def ClearCodeSeparate (base start : Val) (rows : Nat) : Prop :=
  ∀ site < 864, ∀ offset < 8 * rows,
    base + BitVec.ofNat 64 site ≠ start + BitVec.ofNat 64 offset

private theorem clear_next_separate {base start : Val} {rows : Nat}
    (h : ClearCodeSeparate base start (rows + 1)) : ClearCodeSeparate base (start + 8#64) rows := by
  intro site atSite offset inside
  have h' := h site atSite (8 + offset) (by omega)
  change _ ≠ start + BitVec.ofNat 64 8 + BitVec.ofNat 64 offset
  rwa [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

def zeroWords (m : Mem) (start : Val) : Nat → Mem
  | 0 => m
  | k + 1 => zeroWords (m.writeSize .q start 0) (start + 8#64) k

/-- The table clearing observations depend on its mapped placement and the
number of required rows, independently of the previous table contents. -/
def clearRowTrace (base cursor next : Val) : List Access :=
  [.fetch (base + 77#64) 7, .write cursor 8, .retire (base + 84#64),
    .fetch (base + 84#64) 4, .retire (base + 88#64),
    .fetch (base + 88#64) 3, .retire (base + 91#64),
    .fetch (base + 91#64) 2, .retire next]

def clearTrace (base cursor : Val) : Nat → List Access
  | 0 => []
  | rows + 1 =>
    clearRowTrace base cursor (base + if rows = 0 then 93#64 else 77#64) ++
      clearTrace base (cursor + 8#64) rows

theorem clearTrace_bounded (base cursor : Val) (rows : Nat) :
    DataTrace (fun _ => False) (ContainsByte cursor (8 * rows)) (clearTrace base cursor rows) := by
  induction rows generalizing cursor with
  | zero => exact DataTrace.empty _ _
  | succ rows ih =>
    rw [clearTrace]
    apply DataTrace.append
    · unfold clearRowTrace
      intro access live
      simp only [List.mem_cons, List.not_mem_nil, or_false] at live
      rcases live with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact trivial
      intro i hi
      exact ⟨i, by omega, rfl⟩
    · exact (ih (cursor + 8#64)).weaken (fun _ bad => bad)
        (fun _ touch => touch.shiftInto (start := 8) (by omega))

private theorem clear_row_events (base : Val) (s zeroed advanced compared final : Cpu)
    (initial : s.rip = base + 77#64) (zeroing : zeroed.rip = base + 84#64)
    (bump : advanced.rip = base + 88#64) (comparison : compared.rip = base + 91#64) :
    let first : Site := ⟨77, [0x48, 0xc7, 0, 0, 0, 0, 0], ⟨.mov .q (.mem {base := some .rax}) (.imm 0), 7⟩⟩
    let second : Site := ⟨84, [0x48, 0x83, 0xc0, 8], ⟨.bin .add .q (.reg .rax) (.imm 8), 4⟩⟩
    let third : Site := ⟨88, [0x48, 0x39, 0xd0], ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩⟩
    let fourth : Site := ⟨91, [0x72, 0xf0], ⟨.jcc .b (-16), 2⟩⟩
    first.observation s zeroed ++ (second.observation zeroed advanced ++
      (third.observation advanced compared ++ fourth.observation compared final)) =
        clearRowTrace base s.regs.rax final.rip := by
  change [Access.fetch s.rip 7, Access.write (s.regs.rax + 0#64 + 0#64) 8, Access.retire zeroed.rip,
      Access.fetch zeroed.rip 4, Access.retire advanced.rip, Access.fetch advanced.rip 3, Access.retire compared.rip,
      Access.fetch compared.rip 2, Access.retire final.rip] = _
  rw [initial, zeroing, bump, comparison, BitVec.add_zero, BitVec.add_zero]
  rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem clear_one {base : Val} {s : Cpu} {rows : Nat}
    (loaded : ImageLoaded base s.mem) (grant : ClearCodeSeparate base s.regs.rax (rows + 1))
    (live : s.ms = none) (pc : s.rip = base + 77#64)
    (target : canonical (base + 77#64) = true) :
    ∃ t trace, Prefix base s t 4 trace ∧ t.ms = none ∧
      ImageLoaded base t.mem ∧ t.mem = s.mem.writeSize .q s.regs.rax 0 ∧
      t.regs.rax = s.regs.rax + 8#64 ∧ t.regs.rdx = s.regs.rdx ∧
      t.regs.rsi = s.regs.rsi ∧ t.regs.r8 = s.regs.r8 ∧ t.regs.r9 = s.regs.r9 ∧
      t.regs.r10 = s.regs.r10 ∧ t.regs.r11 = s.regs.r11 ∧ t.regs.rcx = s.regs.rcx ∧
      t.regs.rsp = s.regs.rsp ∧
      t.rip = (base + if (s.regs.rax + 8#64).toNat < s.regs.rdx.toNat then 77#64 else 93#64) ∧
      trace = clearRowTrace base s.regs.rax t.rip := by
  let site0 : Site := ⟨77, [0x48, 0xc7, 0, 0, 0, 0, 0], ⟨.mov .q (.mem {base := some .rax}) (.imm 0), 7⟩⟩
  let site1 : Site := ⟨84, [0x48, 0x83, 0xc0, 8], ⟨.bin .add .q (.reg .rax) (.imm 8), 4⟩⟩
  let site2 : Site := ⟨88, [0x48, 0x39, 0xd0], ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩⟩
  let site3 : Site := ⟨91, [0x72, 0xf0], ⟨.jcc .b (-16), 2⟩⟩
  let zeroed := clearWord s
  let advanced := bumpClearCursor zeroed
  let compared := sizeCompareImm advanced .rax advanced.regs.rdx 3
  let final := tableAt compared (base + if (s.regs.rax + 8#64).toNat < s.regs.rdx.toNat then 77#64 else 93#64)
  have i0 : siteAt site0.offset = some site0 := by decide +kernel
  have i1 : siteAt site1.offset = some site1 := by decide +kernel
  have i2 : siteAt site2.offset = some site2 := by decide +kernel
  have i3 : siteAt site3.offset = some site3 := by decide +kernel
  have safe : ImageLoaded base zeroed.mem := by
    apply image_after_word_of_extent loaded
    intro site atSite ⟨offset, hi, writes⟩
    exact grant site atSite offset (by omega) writes
  have pc0 : zeroed.rip = base + 84#64 := by
    change s.rip + 7#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pc1 : advanced.rip = base + 88#64 := by
    change zeroed.rip + 4#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : compared.rip = base + 91#64 := by
    change advanced.rip + 3#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have back : compared.rip + 2#64 - 16#64 = base + 77#64 := by rw [pc2]; bv_omega
  have cmp : compared.flags.cf = decide ((s.regs.rax + 8#64).toNat < s.regs.rdx.toNat) :=
    compareBorrow advanced .rax advanced.regs.rdx 3
  have branch : step site3.instruction compared = final := by
    change step ⟨.jcc .b (-16), 2⟩ compared = _
    rw [belowBack_eval compared live (by rwa [back]), cmp, back, pc2, BitVec.add_assoc]
    by_cases keep : (s.regs.rax + 8#64).toNat < s.regs.rdx.toNat
    · simp only [keep, decide_true, ite_true, final]
    · simp only [keep, decide_false, Bool.false_eq_true, ite_false, final]
      rfl
  have p0 := prefix_endpoint (s := s) (m := zeroed) (site := site0) i0 loaded pc
    (by decide) live live (clearWord_eval s live) (by intro h; cases h)
  have p1 := prefix_endpoint (s := zeroed) (m := advanced) (site := site1) i1 safe pc0
    (by decide) live live (bumpClear_eval zeroed live) (by intro h; cases h)
  have p2 := prefix_endpoint (s := advanced) (m := compared) (site := site2) i2 safe pc1
    (by decide) live live (compareReg_eval advanced .rax .rdx 3 live) (by intro h; cases h)
  have p3 := prefix_endpoint (s := compared) (m := final) (site := site3) i3 safe pc2
    (by decide) live live branch (by intro h; cases h)
  refine ⟨final, _, p0.append (p1.append (p2.append p3)), live, safe, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact clear_row_events base s zeroed advanced compared final pc pc0 pc1 pc2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- Every iteration clears exactly its next eight table bytes. The
loop stops at the supplied table end, with exactly four instructions
per row, while the descriptor, cursor and stack registers stay live. -/
theorem clear_table_observed (remaining : Nat) {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (grant : ClearCodeSeparate base s.regs.rax (remaining + 1))
    (live : s.ms = none) (pc : s.rip = base + 77#64)
    (target : canonical (base + 77#64) = true)
    (extent : s.regs.rdx.toNat = s.regs.rax.toNat + 8 * (remaining + 1)) :
    ∃ t trace, Prefix base s t (4 * (remaining + 1)) trace ∧ t.ms = none ∧
      ImageLoaded base t.mem ∧ t.mem = zeroWords s.mem s.regs.rax (remaining + 1) ∧
      t.regs.rax = s.regs.rdx ∧ t.regs.rdx = s.regs.rdx ∧
      t.regs.rsi = s.regs.rsi ∧ t.regs.r8 = s.regs.r8 ∧ t.regs.r9 = s.regs.r9 ∧
      t.regs.r10 = s.regs.r10 ∧ t.regs.r11 = s.regs.r11 ∧ t.regs.rcx = s.regs.rcx ∧
      t.regs.rsp = s.regs.rsp ∧ t.rip = base + 93#64 ∧
      trace = clearTrace base s.regs.rax (remaining + 1) := by
  induction remaining generalizing s with
  | zero =>
    obtain ⟨t, trace, run, nextLive, image, bytes, cursor, limit, table, src, sourceCount, out, slots, sh, sp, path, observed⟩ :=
      clear_one loaded grant live pc target
    have noWrap : s.regs.rax.toNat + 8 < 2 ^ 64 := by have h := s.regs.rdx.isLt; omega
    have stop : (s.regs.rax + 8#64).toNat = s.regs.rdx.toNat := by
      rw [BitVec.toNat_add]
      change (s.regs.rax.toNat + 8) % (2 ^ 64) = _
      rw [Nat.mod_eq_of_lt noWrap]
      exact extent.symm
    rw [stop, ite_eq_right (Nat.lt_irrefl _)] at path
    refine ⟨t, trace, run, nextLive, image, bytes,
      cursor.trans (BitVec.eq_of_toNat_eq stop), limit, table, src, sourceCount, out, slots, sh, sp, path, ?_⟩
    rw [observed, path]
    simp [clearTrace]
  | succ left ih =>
    obtain ⟨m, first, one, nextLive, image, bytes, cursor, limit, table, src, sourceCount, out, slots, sh, sp, path, observed⟩ :=
      clear_one loaded grant live pc target
    have noWrap : s.regs.rax.toNat + 8 < 2 ^ 64 := by have h := s.regs.rdx.isLt; omega
    have advanced : (s.regs.rax + 8#64).toNat = s.regs.rax.toNat + 8 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt noWrap
    have looping : (s.regs.rax + 8#64).toNat < s.regs.rdx.toNat := by rw [advanced, extent]; omega
    rw [ite_eq_left looping] at path
    have nextSafe : ClearCodeSeparate base m.regs.rax (left + 1) := by
      rw [cursor]
      exact clear_next_separate grant
    have nextExtent : m.regs.rdx.toNat = m.regs.rax.toNat + 8 * (left + 1) := by
      rw [limit, cursor, advanced, extent]
      omega
    obtain ⟨t, rest, tail, finalLive, finalCode, finalBytes, lastCursor, lastLimit, lastTable,
      lastSource, lastCount, lastOutput, lastSlots, lastShift, lastSP, finish, tailObserved⟩ :=
      ih image nextSafe nextLive path nextExtent
    have steps : 4 + 4 * (left + 1) = 4 * (left + 1 + 1) := by omega
    refine ⟨t, _, steps ▸ one.append tail, finalLive, finalCode, ?_, lastCursor.trans limit,
      lastLimit.trans limit, lastTable.trans table, lastSource.trans src, lastCount.trans sourceCount,
      lastOutput.trans out, lastSlots.trans slots, lastShift.trans sh, lastSP.trans sp, finish, ?_⟩
    · rw [finalBytes, bytes, cursor]
      rfl
    · rw [observed, path, tailObserved, cursor]
      simp [clearTrace]


theorem clear_table (remaining : Nat) {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (grant : ClearCodeSeparate base s.regs.rax (remaining + 1))
    (live : s.ms = none) (pc : s.rip = base + 77#64)
    (target : canonical (base + 77#64) = true)
    (extent : s.regs.rdx.toNat = s.regs.rax.toNat + 8 * (remaining + 1)) :
    ∃ t trace, Prefix base s t (4 * (remaining + 1)) trace ∧ t.ms = none ∧
      ImageLoaded base t.mem ∧ t.mem = zeroWords s.mem s.regs.rax (remaining + 1) ∧
      t.regs.rax = s.regs.rdx ∧ t.regs.rdx = s.regs.rdx ∧
      t.regs.rsi = s.regs.rsi ∧ t.regs.r8 = s.regs.r8 ∧ t.regs.r9 = s.regs.r9 ∧
      t.regs.r10 = s.regs.r10 ∧ t.regs.r11 = s.regs.r11 ∧ t.regs.rcx = s.regs.rcx ∧
      t.regs.rsp = s.regs.rsp ∧ t.rip = base + 93#64 := by
  obtain ⟨t, trace, run, nextLive, image, bytes, cursor, limit, table, src, sourceCount, out, slots, sh, sp, path, _⟩ :=
    clear_table_observed remaining loaded grant live pc target extent
  exact ⟨t, trace, run, nextLive, image, bytes, cursor, limit, table, src, sourceCount, out, slots, sh, sp, path⟩

end Snappy.CompressBlock.X86_64
