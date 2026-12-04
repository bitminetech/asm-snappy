import SnappyProofs.CompressBlock.X86_64DataTrace
import SnappyProofs.CompressBlock.X86_64Prefix
import SnappyProofs.CompressBlock.TableCapacity

namespace Snappy.CompressBlock.X86_64

open X86

def sizeCompareImm (s : Cpu) (r : GPR) (v : Val) (len : Nat) : Cpu :=
  { s with
    flags := Flags.sub .q (s.regs.get r) v s.flags
    rip := s.rip + BitVec.ofNat 64 len }

def tableAt (s : Cpu) (offset : Val) : Cpu := { s with rip := offset }

set_option linter.unusedSimpArgs false in
theorem compareImm_eval (s : Cpu) (r : GPR) (v : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg r) (.imm v), len⟩ s = sizeCompareImm s r v len := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc_q, sizeCompareImm]

set_option linter.unusedSimpArgs false in
theorem compareReg_eval (s : Cpu) (r src : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg r) (.reg src), len⟩ s = sizeCompareImm s r (s.regs.get src) len := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc_q, sizeCompareImm]

theorem compareBorrow (s : Cpu) (r : GPR) (v : Val) (len : Nat) :
    (sizeCompareImm s r v len).flags.cf = decide ((s.regs.get r).toNat < v.toNat) := by
  simp only [sizeCompareImm, Flags.sub, Flags.subCF, Value.uval, Value.trunc_q]

set_option linter.unusedSimpArgs false in
theorem aboveEqual_eval (s : Cpu) (jump : Val) (len : Nat) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip + BitVec.ofNat 64 len + jump) = true) :
    step ⟨.jcc .ae jump, len⟩ s =
      tableAt s (s.rip + BitVec.ofNat 64 len + if s.flags.cf then 0 else jump) := by
  cases flag : s.flags.cf <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, flag,
      Cpu.setRipChecked, Cpu.setRip, canonicalTarget, tableAt]

theorem prefix_endpoint {base : Val} {s m : Cpu} {site : Site}
    (linked : siteAt site.offset = some site) (load : ImageLoaded base s.mem)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (within : site.offset < 2 ^ 64)
    (live : s.ms = none) (next : m.ms = none) (computes : step site.instruction s = m)
    (notRet : site.instruction.op ≠ .ret) :
    Prefix base s m 1 (site.observation s m) :=
  Prefix.one ⟨fetched_at linked load pc within, computes, live, next⟩ notRet

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- The actual cap test exits table sizing at 16384 slots and
otherwise reaches the source-length comparison. -/
theorem checked_table_cap {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 49#64)
    (target : canonical (base + 70#64) = true) :
    ∃ final events, Prefix base s final 2 events ∧ final.ms = none ∧
      final.mem = s.mem ∧ final.regs = s.regs ∧
      final.rip = (base + if s.regs.r11.toNat < 16384 then 58#64 else 70#64) ∧
      DataTrace (fun _ => False) (fun _ => False) events := by
  let cmpSite : Site := ⟨49, [0x49, 0x81, 0xfb, 0, 0x40, 0, 0], ⟨.bin .cmp .q (.reg .r11) (.imm 16384), 7⟩⟩
  let brSite : Site := ⟨56, [0x73, 0x0c], ⟨.jcc .ae 12, 2⟩⟩
  let middle := sizeCompareImm s .r11 16384 7
  let final := tableAt middle (base + if s.regs.r11.toNat < 16384 then 58#64 else 70#64)
  have linkedCmp : siteAt cmpSite.offset = some cmpSite := by decide +kernel
  have linkedBr : siteAt brSite.offset = some brSite := by decide +kernel
  have midPC : middle.rip = base + 56#64 := by
    change s.rip + 7#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have brTarget : canonical (middle.rip + 2#64 + 12#64) = true := by
    rw [midPC, BitVec.add_assoc, BitVec.add_assoc]
    exact target
  have selected : step brSite.instruction middle = final := by
    change step ⟨.jcc .ae 12, 2⟩ middle = _
    rw [aboveEqual_eval middle 12 2 live brTarget]
    have cf : middle.flags.cf = decide (s.regs.r11.toNat < 16384) := compareBorrow s .r11 16384 7
    simp only [final, cf, midPC]
    by_cases fits : s.regs.r11.toNat < 16384
    · simp [fits, BitVec.add_assoc]
    · simp [fits, BitVec.add_assoc]
  have first := prefix_endpoint (s := s) (m := middle) (site := cmpSite) linkedCmp image pc (by decide) live live (compareImm_eval s .r11 16384 7 live)
    (by intro h; cases h)
  have second := prefix_endpoint (s := middle) (m := final) (site := brSite) linkedBr image midPC (by decide) live live selected (by intro h; cases h)
  exact ⟨final, _, first.append second, live, rfl, rfl, rfl, (DataTrace.observation (DataTrace.empty _ _)).append (DataTrace.observation (DataTrace.empty _ _))⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- The linked sizing loop stops once the table covers the source,
or advances to the table-size doubling instructions. -/
theorem checked_table_source {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 58#64)
    (target : canonical (base + 70#64) = true) :
    ∃ final events, Prefix base s final 2 events ∧ final.ms = none ∧
      final.mem = s.mem ∧ final.regs = s.regs ∧
      final.rip = (base + if s.regs.r11.toNat < s.regs.r9.toNat then 63#64 else 70#64) ∧
      DataTrace (fun _ => False) (fun _ => False) events := by
  let cmpSite : Site := ⟨58, [0x4d, 0x39, 0xcb], ⟨.bin .cmp .q (.reg .r11) (.reg .r9), 3⟩⟩
  let brSite : Site := ⟨61, [0x73, 0x07], ⟨.jcc .ae 7, 2⟩⟩
  let middle := sizeCompareImm s .r11 s.regs.r9 3
  let final := tableAt middle (base + if s.regs.r11.toNat < s.regs.r9.toNat then 63#64 else 70#64)
  have linkedCmp : siteAt cmpSite.offset = some cmpSite := by decide +kernel
  have linkedBr : siteAt brSite.offset = some brSite := by decide +kernel
  have midPC : middle.rip = base + 61#64 := by
    change s.rip + 3#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have brTarget : canonical (middle.rip + 2#64 + 7#64) = true := by
    rw [midPC, BitVec.add_assoc, BitVec.add_assoc]
    exact target
  have selected : step brSite.instruction middle = final := by
    change step ⟨.jcc .ae 7, 2⟩ middle = _
    rw [aboveEqual_eval middle 7 2 live brTarget]
    have cf : middle.flags.cf = decide (s.regs.r11.toNat < s.regs.r9.toNat) := compareBorrow s .r11 s.regs.r9 3
    simp only [final, cf, midPC]
    by_cases fits : s.regs.r11.toNat < s.regs.r9.toNat
    · simp [fits, BitVec.add_assoc]
    · simp [fits, BitVec.add_assoc]
  have first := prefix_endpoint (s := s) (m := middle) (site := cmpSite) linkedCmp image pc (by decide) live live (compareReg_eval s .r11 .r9 3 live)
    (by intro h; cases h)
  have second := prefix_endpoint (s := middle) (m := final) (site := brSite) linkedBr image midPC (by decide) live live selected (by intro h; cases h)
  exact ⟨final, _, first.append second, live, rfl, rfl, rfl, (DataTrace.observation (DataTrace.empty _ _)).append (DataTrace.observation (DataTrace.empty _ _))⟩

def tableConfigSaved (r : Regs) : Regs := (r.set .rcx 0).set .r11 0

private def doubleInstr : Instr := ⟨.shift .shl .q (.reg .r11) (.imm8 1), 3⟩
private def lowerInstr : Instr := ⟨.un .dec .d (.reg .rcx), 2⟩
private def backInstr : Instr := ⟨.jmp (.rel (-21)), 2⟩

set_option linter.unusedSimpArgs false in
private theorem double_exec (s : Cpu) (live : s.ms = none) :
    let t := step doubleInstr s
    t.regs.r11 = s.regs.r11 <<< (1 : Nat) ∧ t.regs.r9 = s.regs.r9 ∧ t.regs.rcx = s.regs.rcx ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 3#64 ∧
      tableConfigSaved t.regs = tableConfigSaved s.regs := by
  simp [doubleInstr, step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get,
    Regs.set, Value.writeView, Value.trunc_q, tableConfigSaved]

set_option linter.unusedSimpArgs false in
private theorem lower_exec (s : Cpu) (live : s.ms = none) (shift : s.regs.rcx.toNat < 2 ^ 32) :
    let t := step lowerInstr s
    t.regs.rcx = Value.trunc .d (s.regs.rcx - 1#64) ∧ t.regs.r9 = s.regs.r9 ∧ t.regs.r11 = s.regs.r11 ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 2#64 ∧
      tableConfigSaved t.regs = tableConfigSaved s.regs := by
  have value : Value.trunc .d s.regs.rcx = s.regs.rcx := by
    apply BitVec.eq_of_toNat_eq
    simp only [Value.trunc, BitVec.toNat_and, show Size.d.mask.toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt shift]
  have truncTwice (a : Val) : Value.trunc .d (Value.trunc .d a) = Value.trunc .d a := by
    unfold Value.trunc
    rw [BitVec.and_assoc, BitVec.and_self]
  simp [lowerInstr, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Regs.set,
    Flags.subResult, Value.writeView, value, truncTwice, tableConfigSaved]

set_option linter.unusedSimpArgs false in
private theorem back_eval (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 2#64 - 21#64) = true) :
    step backInstr s = tableAt s (s.rip + 2#64 - 21#64) := by
  have addNeg : s.rip + 2#64 + 18446744073709551595#64 = s.rip + 2#64 - 21#64 := by bv_omega
  simp [backInstr, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, addNeg, target, tableAt]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem grow_table {base : Val} {s : Cpu} {level : Nat} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 63#64)
    (target : canonical (base + 49#64) = true) (levelFit : level < 6)
    (slots : s.regs.r11.toNat = tableCapacity level) (hashShift : s.regs.rcx.toNat = tableShift level) :
    ∃ final events, Prefix base s final 3 events ∧ final.ms = none ∧ final.mem = s.mem ∧
      final.regs.r9 = s.regs.r9 ∧ final.rip = base + 49#64 ∧
      final.regs.r11.toNat = tableCapacity (level + 1) ∧
      final.regs.rcx.toNat = tableShift (level + 1) ∧
      tableConfigSaved final.regs = tableConfigSaved s.regs ∧
      DataTrace (fun _ => False) (fun _ => False) events := by
  let doubleSite : Site := ⟨63, [0x49, 0xd1, 0xe3], doubleInstr⟩
  let lowerSite : Site := ⟨66, [0xff, 0xc9], lowerInstr⟩
  let backSite : Site := ⟨68, [0xeb, 0xeb], backInstr⟩
  let a := step doubleInstr s
  let b := step lowerInstr a
  let final := tableAt b (base + 49#64)
  have sa : siteAt doubleSite.offset = some doubleSite := by decide +kernel
  have sb : siteAt lowerSite.offset = some lowerSite := by decide +kernel
  have sc : siteAt backSite.offset = some backSite := by decide +kernel
  obtain ⟨r11a, r9a, rcxa, memA, liveA, pcA, savedA⟩ := double_exec s live
  have shiftBound : a.regs.rcx.toNat < 2 ^ 32 := by
    rw [rcxa, hashShift]
    unfold tableShift
    omega
  obtain ⟨rcxb, r9b, r11b, memB, liveB, pcB, savedB⟩ := lower_exec a liveA shiftBound
  have aPC : a.rip = base + 66#64 := by
    rw [pcA, pc, BitVec.add_assoc]
    rfl
  have bPC : b.rip = base + 68#64 := by
    rw [pcB, aPC, BitVec.add_assoc]
    rfl
  have back : b.rip + 2#64 - 21#64 = base + 49#64 := by rw [bPC]; bv_omega
  have computes : step backInstr b = final := by
    rw [back_eval b liveB (by rwa [back]), back]
  have imgA : ImageLoaded base a.mem := by rwa [memA]
  have imgB : ImageLoaded base b.mem := by rwa [memB, memA]
  have stepA := prefix_endpoint (s := s) (m := a) (site := doubleSite) sa image pc
    (by decide) live liveA rfl (by intro bad; cases bad)
  have stepB := prefix_endpoint (s := a) (m := b) (site := lowerSite) sb imgA aPC
    (by decide) liveA liveB rfl (by intro bad; cases bad)
  have stepC := prefix_endpoint (s := b) (m := final) (site := backSite) sc imgB bPC
    (by decide) liveB liveB computes (by intro bad; cases bad)
  refine ⟨final, _, stepA.append (stepB.append stepC), liveB, memB.trans memA, r9b.trans r9a, rfl, ?_, ?_, savedB.trans savedA, (DataTrace.observation (DataTrace.empty _ _)).append ((DataTrace.observation (DataTrace.empty _ _)).append (DataTrace.observation (DataTrace.empty _ _)))⟩
  · change b.regs.r11.toNat = _
    rw [r11b, r11a, BitVec.toNat_shiftLeft, slots, Nat.shiftLeft_eq, tableCapacity_succ]
    have cap := (tableCapacity_bounds (by omega : level ≤ 6)).2
    exact Nat.mod_eq_of_lt (by omega)
  · change b.regs.rcx.toNat = _
    rw [rcxb, Value.trunc, BitVec.toNat_and, show Size.d.mask.toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub_of_le, rcxa, hashShift]
    · unfold tableShift
      change (24 - level - 1) % 2 ^ 32 = _
      have small : 24 - level - 1 < 2 ^ 32 := by omega
      rw [Nat.mod_eq_of_lt small]
      omega
    · rw [rcxa]
      change 1 ≤ s.regs.rcx.toNat
      rw [hashShift]
      unfold tableShift
      omega


/-- The smallest allowed table that covers the source, or the table
at the protocol's maximum size. -/
structure TableSelection (length level : Nat) : Prop where
  within : level ≤ 6
  enough : length ≤ tableCapacity level ∨ level = 6
  earlier : ∀ smaller < level, tableCapacity smaller < length

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- The linked sizing loop starts from any admitted sizing level and
completes within seven instructions per remaining doubling. -/
theorem choose_table (fuel : Nat) {base : Val} {initial : Cpu} {level : Nat}
    (fits : level + fuel = 6) (image : ImageLoaded base initial.mem)
    (live : initial.ms = none) (pc : initial.rip = base + 49#64)
    (startBranch : canonical (base + 49#64) = true) (exitBranch : canonical (base + 70#64) = true)
    (slots : initial.regs.r11.toNat = tableCapacity level)
    (hashShift : initial.regs.rcx.toNat = tableShift level)
    (earlier : ∀ earlier < level, tableCapacity earlier < initial.regs.r9.toNat) :
    ∃ final trace steps chosen, Prefix base initial final steps trace ∧
      steps ≤ 7 * fuel + 4 ∧ final.ms = none ∧ final.mem = initial.mem ∧
      final.regs.r9 = initial.regs.r9 ∧ final.rip = base + 70#64 ∧
      final.regs.r11.toNat = tableCapacity chosen ∧ final.regs.rcx.toNat = tableShift chosen ∧
      TableSelection initial.regs.r9.toNat chosen ∧
      tableConfigSaved final.regs = tableConfigSaved initial.regs ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  induction fuel generalizing level initial with
  | zero =>
    have levelTop : level = 6 := by omega
    subst level
    obtain ⟨final, trace, run, keepsLive, mem, regs, ended, capTrace⟩ := checked_table_cap image live pc exitBranch
    have atCap : initial.regs.r11.toNat = 16384 := slots.trans tableCapacity_cap
    simp only [atCap, Nat.lt_irrefl, ite_false] at ended
    exact ⟨final, trace, 2, 6, run, by decide, keepsLive, mem,
      congrArg Regs.r9 regs, ended, by rw [regs]; exact slots, by rw [regs]; exact hashShift,
      ⟨by decide, .inr rfl, earlier⟩, congrArg tableConfigSaved regs, capTrace⟩
  | succ fuel ih =>
    have levelFit : level < 6 := by omega
    have underCap : tableCapacity level < 16384 := by
      unfold tableCapacity
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show 8 + level < 14 by omega)
    obtain ⟨checked, capTrace, capRun, capLive, capMem, capRegs, capEnded, capData⟩ :=
      checked_table_cap image live pc exitBranch
    have firstPC : checked.rip = base + 58#64 := by simpa [slots, underCap] using capEnded
    have firstImage : ImageLoaded base checked.mem := by rwa [capMem]
    obtain ⟨sized, sourceTrace, sourceRun, sourceLive, sourceMem, sourceRegs, sourceEnded, sourceData⟩ :=
      checked_table_source firstImage capLive firstPC exitBranch
    have sameRegs := sourceRegs.trans capRegs
    have sameMem := sourceMem.trans capMem
    by_cases enough : initial.regs.r9.toNat ≤ tableCapacity level
    · have outputPC : sized.rip = base + 70#64 := by
        simpa [capRegs, slots, Nat.not_lt_of_ge enough] using sourceEnded
      exact ⟨sized, _, 4, level, capRun.append sourceRun, by omega, sourceLive, sameMem,
        congrArg Regs.r9 sameRegs, outputPC, by rw [sameRegs]; exact slots,
        by rw [sameRegs]; exact hashShift, ⟨by omega, .inl enough, earlier⟩, congrArg tableConfigSaved sameRegs, capData.append sourceData⟩
    · have short : tableCapacity level < initial.regs.r9.toNat := by omega
      have growPC : sized.rip = base + 63#64 := by
        simpa [capRegs, slots, short] using sourceEnded
      have growImage : ImageLoaded base sized.mem := by rwa [sameMem]
      have currentSlots := congrArg (fun r : Regs => r.r11.toNat) sameRegs
      have currentShift := congrArg (fun r : Regs => r.rcx.toNat) sameRegs
      obtain ⟨grown, growTrace, growRun, growLive, growMem, grownCount, growEnd, grownSlots, grownShift, growSaved, growData⟩ :=
        grow_table growImage sourceLive growPC startBranch levelFit
          (currentSlots.trans slots) (currentShift.trans hashShift)
      have countSame : grown.regs.r9 = initial.regs.r9 := grownCount.trans (congrArg Regs.r9 sameRegs)
      have recurseEarlier : ∀ k < level + 1, tableCapacity k < grown.regs.r9.toNat := by
        rw [countSame]
        intro k before
        by_cases same : k = level
        · simpa [same] using short
        · exact earlier k (by omega)
      have growMemory := growMem.trans sameMem
      have nextImage : ImageLoaded base grown.mem := by rwa [growMemory]
      obtain ⟨final, rest, steps, chosen, restRun, budget, finalLive, finalMem, finalCount, finalPC,
        finalSlots, finalShift, selection, finalSaved, restData⟩ := ih (level := level + 1) (by omega) nextImage growLive growEnd
          grownSlots grownShift recurseEarlier
      have chooses : TableSelection initial.regs.r9.toNat chosen := by simpa only [countSame] using selection
      exact ⟨final, _, 7 + steps, chosen, ((capRun.append sourceRun).append growRun).append restRun,
        by omega, finalLive, finalMem.trans growMemory, finalCount.trans countSame, finalPC,
        finalSlots, finalShift, chooses, finalSaved.trans (growSaved.trans (congrArg tableConfigSaved sameRegs)),
        ((capData.append sourceData).append growData).append restData⟩


end Snappy.CompressBlock.X86_64
