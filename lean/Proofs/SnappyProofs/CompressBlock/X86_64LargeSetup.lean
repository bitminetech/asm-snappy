import SnappyProofs.CompressBlock.X86_64ResetSearch
import SnappyProofs.CompressBlock.X86_64ProbeLoop
import SnappyProofs.CompressBlock.X86_64TableSetup

namespace Snappy.CompressBlock.X86_64

open X86

structure LayoutStable (s t : Cpu) : Prop where
  source : t.regs.r8 = s.regs.r8
  size : t.regs.r9 = s.regs.r9
  cursor : t.regs.r10 = s.regs.r10
  table : t.regs.rsi = s.regs.rsi
  stack : t.regs.rsp = s.regs.rsp

theorem LayoutStable.trans {s t u : Cpu} (a : LayoutStable s t) (b : LayoutStable t u) :
    LayoutStable s u :=
  ⟨b.source.trans a.source, b.size.trans a.size, b.cursor.trans a.cursor, b.table.trans a.table, b.stack.trans a.stack⟩

theorem LayoutStable.ofRegs {s t : Cpu} (regs : t.regs = s.regs) : LayoutStable s t :=
  ⟨congrArg Regs.r8 regs, congrArg Regs.r9 regs, congrArg Regs.r10 regs, congrArg Regs.rsi regs, congrArg Regs.rsp regs⟩

private theorem sizing_stable {s t : Cpu} (regs : tableConfigSaved t.regs = tableConfigSaved s.regs) :
    LayoutStable s t := by
  constructor
  · change (tableConfigSaved t.regs).r8 = (tableConfigSaved s.regs).r8; exact congrArg Regs.r8 regs
  · change (tableConfigSaved t.regs).r9 = (tableConfigSaved s.regs).r9; exact congrArg Regs.r9 regs
  · change (tableConfigSaved t.regs).r10 = (tableConfigSaved s.regs).r10; exact congrArg Regs.r10 regs
  · change (tableConfigSaved t.regs).rsi = (tableConfigSaved s.regs).rsi; exact congrArg Regs.rsi regs
  · change (tableConfigSaved t.regs).rsp = (tableConfigSaved s.regs).rsp; exact congrArg Regs.rsp regs

private theorem seeded_stable {s t : Cpu} (regs : searchSeedSaved t.regs = searchSeedSaved s.regs) :
    LayoutStable s t := by
  constructor
  · change (searchSeedSaved t.regs).r8 = (searchSeedSaved s.regs).r8; exact congrArg Regs.r8 regs
  · change (searchSeedSaved t.regs).r9 = (searchSeedSaved s.regs).r9; exact congrArg Regs.r9 regs
  · change (searchSeedSaved t.regs).r10 = (searchSeedSaved s.regs).r10; exact congrArg Regs.r10 regs
  · change (searchSeedSaved t.regs).rsi = (searchSeedSaved s.regs).rsi; exact congrArg Regs.rsi regs
  · change (searchSeedSaved t.regs).rsp = (searchSeedSaved s.regs).rsp; exact congrArg Regs.rsp regs

private theorem table_rows (level : Nat) : 4 * (tableCapacity level / 4) = tableCapacity level := by
  unfold tableCapacity
  rw [show 8 + level = 2 + (6 + level) by omega, Nat.pow_add]
  change 4 * (4 * 2 ^ (6 + level) / 4) = 4 * 2 ^ (6 + level)
  omega

private theorem table_clear_layout {base table : Val} {level : Nat}
    (separated : TableCodeSeparate base table (tableCapacity level)) :
    ClearCodeSeparate base table (tableCapacity level / 4) := by
  intro site inCode offset inTable hit
  have decomposition : 2 * (offset / 2) + offset % 2 = offset := by omega
  have inside : offset / 2 < tableCapacity level := by have equation := table_rows level; omega
  apply separated site inCode (offset / 2) inside
  refine ⟨offset % 2, by omega, ?_⟩
  rw [tableEntry, BitVec.add_assoc, BitVec.ofNat_add_ofNat, decomposition]
  exact hit

private theorem table_clear_frame {m : Mem} {table : Val} {level : Nat} :
    OutsideTableFrame table (tableCapacity level) m (zeroWords m table (tableCapacity level / 4)) := by
  intro loc outside
  apply zeroWords_frame
  rintro ⟨offset, inTable, hit⟩
  have decomposition : 2 * (offset / 2) + offset % 2 = offset := by omega
  have inside : offset / 2 < tableCapacity level := by have equation := table_rows level; omega
  apply outside (offset / 2) inside
  refine ⟨offset % 2, by omega, ?_⟩
  rw [tableEntry, BitVec.add_assoc, BitVec.ofNat_add_ofNat, decomposition]
  exact hit

/-- The complete linked long-input setup chooses the minimum table,
clears it, hashes the first candidate word, and enters the scan invariant. -/
theorem initialize_search {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 28#64) (live : s.ms = none) (large : 17 ≤ s.regs.r9.toNat)
    (length : s.regs.r9.toNat ≤ 65536) (tableFit : s.regs.rsi.toNat + 32768 < 2 ^ 64)
    (canon : ∀ i < 864, canonical (base + BitVec.ofNat 64 i) = true)
    (codeSeparate : TableCodeSeparate base s.regs.rsi 16384) :
    ∃ t level n trace, Prefix base s t n trace ∧ n ≤ 16445 ∧ t.rip = base + 129#64 ∧ t.ms = none ∧
      ImageLoaded base t.mem ∧ LayoutStable s t ∧
      TableSelection s.regs.r9.toNat level ∧ t.regs.rbp = 1 ∧ t.regs.r13 = 0 ∧
      ProbeState t level ∧ OutsideTableFrame s.regs.rsi (tableCapacity level) s.mem t.mem ∧
      DataTrace (ContainsByte s.regs.r8 s.regs.r9.toNat) (ProbeWrites s level) trace ∧
      (∀ address, ProbeWrites s level address → WrittenBytes trace address) := by
  obtain ⟨a, first, opened, aPC, aLive, aMem, aRegs, firstData⟩ :=
    long_input_dispatch image pc live large (canon _ (by decide))
  have aImage : ImageLoaded base a.mem := by rwa [aMem]
  have aSlots : a.regs.r11.toNat = tableCapacity 0 := by rw [aRegs]; rfl
  have aShift : a.regs.rcx.toNat = tableShift 0 := by rw [aRegs]; rfl
  have aStable : LayoutStable s a :=
    ⟨by rw [aRegs]; rfl, by rw [aRegs]; rfl, by rw [aRegs]; rfl, by rw [aRegs]; rfl, by rw [aRegs]; rfl⟩
  obtain ⟨b, second, sizing, level, chosen, sizedBound, bLive, bMem, bCount, bPC, bSlots, bShift, selected, bSaved, secondData⟩ :=
    choose_table 6 (level := 0) rfl aImage aLive aPC (canon _ (by decide)) (canon _ (by decide))
      aSlots aShift (by intro i hi; omega)
  have bStable : LayoutStable s b := aStable.trans (sizing_stable bSaved)
  have bImage : ImageLoaded base b.mem := by rwa [bMem]
  have cap := (tableCapacity_bounds selected.within).2
  have bRoom : b.regs.rsi.toNat + 2 * tableCapacity level < 2 ^ 64 := by rw [bStable.table]; omega
  have bSafe : TableCodeSeparate base b.regs.rsi (tableCapacity level) := by
    rw [bStable.table]
    exact fun i hi slot within => codeSeparate i hi slot (by omega)
  obtain ⟨c, third, cleared, cPC, cLive, cImage, cMem, cSrc, cLen, cDest, cSlots, cShift, cTable, cStack, thirdData, clearedAll⟩ :=
    setup_and_clear bImage bPC bLive (canon _ (by decide)) selected.within bSlots bRoom (table_clear_layout bSafe)
  have cStable : LayoutStable s c := bStable.trans ⟨cSrc, cLen, cDest, cTable, cStack⟩
  have cShiftValue : c.regs.rcx.toNat = tableShift level := by rwa [cShift]
  have cSmallShift : c.regs.rcx.toNat < 32 := by rw [cShiftValue]; unfold tableShift; omega
  obtain ⟨d, fourth, seeded, dPC, dLive, dMem, dLimit, dPending, dPos, dHash, dFrame, fourthData⟩ :=
    start_search cImage cPC cLive cSmallShift
  have dStable := cStable.trans (seeded_stable dFrame)
  have dImage : ImageLoaded base d.mem := by rwa [dMem]
  obtain ⟨t, fifth, reset, tPC, tMem, tLive, tRegs, fifthData⟩ := reset_search dImage dPC dLive
  have tStable : LayoutStable s t := dStable.trans
    ⟨by rw [tRegs]; rfl, by rw [tRegs]; rfl, by rw [tRegs]; rfl, by rw [tRegs]; rfl, by rw [tRegs]; rfl⟩
  have tImage : ImageLoaded base t.mem := by rwa [tMem]
  have tPos : t.regs.rbp = 1 := by rw [tRegs]; exact dPos
  have tPending : t.regs.r13 = 0 := by rw [tRegs]; exact dPending
  have tShift : t.regs.rcx.toNat = tableShift level := by
    rw [tRegs]
    have same := congrArg Regs.rcx dFrame
    change d.regs.rcx = c.regs.rcx at same
    change d.regs.rcx.toNat = _
    rwa [same]
  have memory : t.mem = zeroWords s.mem s.regs.rsi (tableCapacity level / 4) := by
    rw [tMem, dMem, cMem, bMem, aMem, bStable.table]
  refine ⟨t, level, _, first ++ (second ++ (third ++ (fourth ++ fifth))),
    opened.append (chosen.append (cleared.append (seeded.append reset))), by omega, tPC, tLive,
    tImage, tStable, ?_, tPos, tPending, ?_, ?_, ?_, ?_⟩
  · rw [← aStable.size]
    exact selected
  · refine ⟨?_, ?_, ?_, ?_, ?_, tShift, ?_, ?_⟩
    · rwa [tStable.size]
    · rw [tStable.size, tPos]; change 1 ≤ s.regs.r9.toNat; omega
    · rw [tPending, tPos]; decide
    · rw [tStable.size, tRegs]
      change d.regs.r12.toNat = _
      rw [dLimit, cStable.size, BitVec.toNat_sub_of_le]
      · rfl
      · rw [BitVec.le_def]; change 15 ≤ s.regs.r9.toNat; omega
    · rw [tPos, tRegs]
      exact SearchCursor.start (by decide)
    · rw [tRegs]
      change d.regs.r15.toNat < _
      rw [dHash, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), cShiftValue]
      exact hashWord_bound _ selected.within
    · rw [memory, tStable.table, tPos]
      have room : 8 * (tableCapacity level / 4) ≤ 2 ^ 64 := by omega
      have zeroed := table_initialized s.mem s.regs.rsi (tableCapacity level / 4) room 1 (by decide)
      rw [table_rows] at zeroed
      exact zeroed
  · rw [memory]
    exact table_clear_frame
  · rw [bStable.table] at thirdData
    rw [cStable.source] at fourthData
    have narrow {events : List Access} (quiet : DataTrace (fun _ => False) (fun _ => False) events) :
        DataTrace (ContainsByte s.regs.r8 s.regs.r9.toNat) (ProbeWrites s level) events :=
      quiet.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)
    have seededData := fourthData.weaken
      (r' := ContainsByte s.regs.r8 s.regs.r9.toNat) (w' := ProbeWrites s level)
      (fun _ inside => inside.shiftInto (start := 1) (by omega)) (fun _ bad => bad.elim)
    exact (narrow firstData).append ((narrow secondData).append
      ((thirdData.weaken (fun _ bad => bad.elim) (fun _ inside => inside)).append
        (seededData.append (narrow fifthData))))
  · intro address touched
    rw [bStable.table] at clearedAll
    exact WrittenBytes.append.mpr (.inr (WrittenBytes.append.mpr (.inr
      (WrittenBytes.append.mpr (.inl (clearedAll address touched))))))

end Snappy.CompressBlock.X86_64
