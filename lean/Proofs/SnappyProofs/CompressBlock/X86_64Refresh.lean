import SnappyProofs.CompressBlock.X86_64RehashStages
import SnappyProofs.CompressBlock.X86_64TableSource
import SnappyProofs.CompressBlock.X86_64LargeSetup

namespace Snappy.CompressBlock.X86_64

open X86

def refreshSaved (r : Regs) : Regs := ((probeSaved r).set .r11 0).set .rdx 0

structure RefreshState (s : Cpu) (level : Nat) : Prop where
  count : s.regs.r9.toNat ≤ 65536
  positive : 0 < s.regs.r14.toNat
  pending : s.regs.r13 = s.regs.r14
  limit : s.regs.r12.toNat = s.regs.r9.toNat - 15
  within : s.regs.r14.toNat < s.regs.r12.toNat
  shift : s.regs.rcx.toNat = tableShift level
  table : PriorTable s.mem s.regs.rsi (tableCapacity level) s.regs.r14.toNat

inductive RefreshResult (base : Val) (level : Nat) (s t : Cpu) : Nat → Prop where
  | matched (pc : t.rip = base + 311#64) (position : t.regs.r14 = s.regs.r14)
      (earlier : t.regs.rdi.toNat < s.regs.r14.toNat)
      (same : sourceDword t.mem s.regs.r8 t.regs.r14 = sourceDword t.mem s.regs.r8 t.regs.rdi)
      (inside : t.regs.r14.toNat + 4 ≤ s.regs.r9.toNat)
      (prior : PriorTable t.mem s.regs.rsi (tableCapacity level) (s.regs.r14.toNat + 1)) :
      RefreshResult base level s t 14
  | restart (pc : t.rip = base + 129#64) (search : ProbeState t level)
      (position : t.regs.rbp.toNat = s.regs.r14.toNat + 1) :
      RefreshResult base level s t 23

private theorem refresh_index_bound (word shift : Val) {level : Nat} (fit : level ≤ 6)
    (config : shift.toNat = tableShift level) :
    (refreshIndex word shift).toNat < tableCapacity level := by
  unfold refreshIndex
  rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), config]
  exact hashWord_bound _ fit

private theorem previous_value (s : Cpu) (positive : 0 < s.regs.r14.toNat) :
    (s.regs.r14 - 1#64).toNat = s.regs.r14.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le]
  · rfl
  · rw [BitVec.le_def]
    exact positive

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- The linked refresh maintains a strict predecessor table for the
next probe, or commits a new match without emitting an empty literal. -/
theorem refresh_and_resume {s : Cpu} {base : Val} {level : Nat}
    (image : ImageLoaded base s.mem) (pc : s.rip = base + 488#64) (live : s.ms = none)
    (fit : level ≤ 6) (inv : RefreshState s level)
    (code : TableCodeSeparate base s.regs.rsi (tableCapacity level))
    (source : TableSourceSeparate s.regs.r8 s.regs.rsi s.regs.r9.toNat (tableCapacity level))
    (canonicalMatch : canonical (base + 311#64) = true)
    (canonicalRestart : canonical (base + 121#64) = true) :
    ∃ t n trace, Prefix base s t n trace ∧ t.ms = none ∧ ImageLoaded base t.mem ∧ LayoutStable s t ∧
      refreshSaved t.regs = refreshSaved s.regs ∧ OutsideTableFrame s.regs.rsi (tableCapacity level) s.mem t.mem ∧
      RefreshResult base level s t n ∧ DataTrace (ProbeReads s level) (ProbeWrites s level) trace := by
  have cap := (tableCapacity_bounds fit).2
  have inside : s.regs.r14.toNat + 4 ≤ s.regs.r9.toNat := by
    have margin := inv.limit
    have within := inv.within
    omega
  have tShift : s.regs.rcx.toNat < 32 := by rw [inv.shift]; unfold tableShift; omega
  obtain ⟨a, first, firstUpdate, aPC, aLive, aRegs, aMem, firstData⟩ := refresh_first image pc live tShift
  have prevIndex := refresh_index_bound (refreshWord s) s.regs.rcx fit inv.shift
  have prevCode : ∀ i < 864, ¬ContainsByte (oldRefreshSlot s) 2 (base + BitVec.ofNat 64 i) :=
    fun i hi => code i hi _ prevIndex
  have aImage : ImageLoaded base a.mem := by rw [aMem]; exact image_after_slot image prevCode
  have aShift : a.regs.rcx.toNat < 32 := by rw [aRegs]; exact tShift
  have before : (s.regs.r14 - 1#64).toNat < s.regs.r14.toNat := by
    rw [previous_value s inv.positive]
    have positive := inv.positive
    omega
  have firstTable : PriorTable a.mem s.regs.rsi (tableCapacity level) s.regs.r14.toNat := by
    rw [aMem]
    exact table_update_prior inv.table cap prevIndex (by change (s.regs.r14 - 1#64).toNat < 65536; have bound := inv.count; omega) before
  have firstFrame : OutsideTableFrame s.regs.rsi (tableCapacity level) s.mem a.mem := by
    rw [aMem]
    exact table_write_frame prevIndex
  obtain ⟨b, second, secondUpdate, bPC, bLive, bRegs, bMem, secondData⟩ := refresh_second aImage aPC aLive aShift
  have midIndex : (refreshIndex (a.regs.rdx >>> (8 : Nat)) a.regs.rcx).toNat < tableCapacity level := by
    apply refresh_index_bound _ _ fit
    rw [aRegs]
    exact inv.shift
  have aTable : a.regs.rsi = s.regs.rsi := by rw [aRegs]; rfl
  have aPosition : a.regs.r14 = s.regs.r14 := by rw [aRegs]; rfl
  have address : currentRefreshSlot a =
      tableEntry s.regs.rsi (refreshIndex (a.regs.rdx >>> (8 : Nat)) a.regs.rcx).toNat := by
    unfold currentRefreshSlot
    rw [aTable]
  have bImage : ImageLoaded base b.mem := by
    rw [bMem, address]
    apply image_after_slot aImage
    exact fun i hi => code i hi _ midIndex
  have secondFrame : OutsideTableFrame s.regs.rsi (tableCapacity level) a.mem b.mem := by
    rw [bMem, address]
    exact table_write_frame midIndex
  have memFrame := firstFrame.trans secondFrame
  have predecessor : b.regs.rdi.toNat < s.regs.r14.toNat := by
    rw [bRegs]
    change (currentRefreshCandidate a).toNat < _
    rw [currentRefreshCandidate, address]
    exact firstTable _ midIndex
  have bound : s.regs.r14.toNat < 65536 := by have limit := inv.count; omega
  have updated : PriorTable b.mem s.regs.rsi (tableCapacity level) (s.regs.r14.toNat + 1) := by
    rw [bMem, address, aPosition]
    exact table_update_prior (fun i hi => Nat.lt_succ_of_lt (firstTable i hi)) cap midIndex bound (by omega)
  have bPosition : b.regs.r14 = s.regs.r14 := by rw [bRegs]; exact aPosition
  have bSource : b.regs.r8 = s.regs.r8 := by rw [bRegs, aRegs]; rfl
  have bRdx : b.regs.rdx = a.regs.rdx >>> (8 : Nat) := by rw [bRegs]; rfl
  have aRdx : a.regs.rdx = refreshWord s := by rw [aRegs]; rfl
  have active : Value.trunc .d b.regs.rdx = sourceDword b.mem s.regs.r8 s.regs.r14 := by
    rw [memFrame.source_dword source inside, bRdx, aRdx]
    unfold refreshWord sourceDword
    have slice := refresh_dword_slice s.mem (s.regs.r8 + s.regs.r14 - 1) 1 (by decide)
    have address' : s.regs.r8 + s.regs.r14 - 1 + BitVec.ofNat 64 1 = s.regs.r8 + s.regs.r14 := by bv_omega
    rwa [address'] at slice
  obtain ⟨c, third, compared, cLive, cMem, cRegs, cPC, thirdData⟩ :=
    compare_refreshed_word bImage bPC bLive canonicalMatch
  have cImage : ImageLoaded base c.mem := by rwa [cMem]
  have cFrame : refreshSaved c.regs = refreshSaved s.regs := by rw [cRegs, bRegs, aRegs]; rfl
  have cLayout : LayoutStable s c :=
    ⟨by rw [cRegs,bRegs,aRegs]; rfl, by rw [cRegs,bRegs,aRegs]; rfl, by rw [cRegs,bRegs,aRegs]; rfl,
     by rw [cRegs,bRegs,aRegs]; rfl, by rw [cRegs,bRegs,aRegs]; rfl⟩
  have cPending : c.regs.r13 = s.regs.r13 := by rw [cRegs,bRegs,aRegs]; rfl
  have cLimit : c.regs.r12 = s.regs.r12 := by rw [cRegs,bRegs,aRegs]; rfl
  have cShift : c.regs.rcx = s.regs.rcx := by rw [cRegs,bRegs,aRegs]; rfl
  have cPosition : c.regs.r14 = s.regs.r14 := by rw [cRegs]; exact bPosition
  have tableSlice {index : Nat} {loc : Val} (mapped : index < tableCapacity level)
      (inside : ContainsByte (tableEntry s.regs.rsi index) 2 loc) : ProbeWrites s level loc := by
    unfold tableEntry at inside
    exact inside.shiftInto (by omega)
  have sourceSlice {pos : Val} {width : Nat} {loc : Val} (inside : pos.toNat + width ≤ s.regs.r9.toNat)
      (touched : ContainsByte (s.regs.r8 + pos) width loc) : ProbeReads s level loc := by
    apply Or.inl
    apply ContainsByte.shiftInto (start := pos.toNat) (size := width) _ inside
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact touched
  have sourceWindow : (s.regs.r14 - 1#64).toNat + 8 ≤ s.regs.r9.toNat := by
    rw [previous_value s inv.positive]
    have margin := inv.limit
    have within := inv.within
    omega
  have firstGrant : DataTrace (ProbeReads s level) (ProbeWrites s level) first := by
    apply firstData.weaken
    · intro loc read
      have assoc : s.regs.r8 + s.regs.r14 - 1#64 = s.regs.r8 + (s.regs.r14 - 1#64) := by bv_omega
      rw [assoc] at read
      exact sourceSlice sourceWindow read
    · exact fun _ touch => tableSlice prevIndex touch
  have secondGrant : DataTrace (ProbeReads s level) (ProbeWrites s level) second := by
    rw [address] at secondData
    exact secondData.weaken (fun _ touch => .inr (tableSlice midIndex touch)) (fun _ touch => tableSlice midIndex touch)
  have thirdGrant : DataTrace (ProbeReads s level) (ProbeWrites s level) third := by
    rw [bSource] at thirdData
    exact thirdData.weaken (fun _ touch => sourceSlice (by omega) touch) (fun _ bad => bad.elim)
  have firstGrants := firstGrant.append (secondGrant.append thirdGrant)
  have ran := firstUpdate.append (secondUpdate.append compared)
  by_cases agrees : Value.trunc .d b.regs.rdx = Value.trunc .d (sourceWord b .d .rdi)
  · rw [ite_eq_left agrees] at cPC
    refine ⟨c, 14, _, ran, cLive, cImage, cLayout, cFrame, ?_, .matched cPC cPosition ?_ ?_ ?_ ?_, firstGrants⟩
    · rwa [cMem]
    · rwa [cRegs]
    · rw [active, sourceWord_dword] at agrees
      rw [cMem, cRegs]
      change sourceDword b.mem s.regs.r8 b.regs.r14 = sourceDword b.mem s.regs.r8 b.regs.rdi
      rw [bPosition]
      have backing : sourceWord b .d .rdi = sourceDword b.mem s.regs.r8 b.regs.rdi := by
        unfold sourceWord sourceDword
        rw [bSource]
        rfl
      exact agrees.trans backing
    · rwa [cPosition]
    · rwa [cMem]
  · rw [ite_eq_right agrees] at cPC
    have currentShift : c.regs.rcx.toNat < 32 := by rwa [cShift]
    obtain ⟨d, fourth, lastWord, dPC, dLive, dMem, dHash, dPosition, dFrame, lastData⟩ :=
      refresh_third cImage cPC cLive currentShift canonicalRestart
    have dImage : ImageLoaded base d.mem := by rwa [dMem]
    obtain ⟨t, fifth, reset, tPC, tMem, tLive, tRegs, resetData⟩ := reset_search dImage dPC dLive
    have tImage : ImageLoaded base t.mem := by rwa [tMem]
    have tPres : refreshSaved t.regs = refreshSaved s.regs := by
      rw [tRegs]
      change refreshSaved d.regs = _
      exact (congrArg (fun r : Regs => r.set .r11 0) dFrame).trans cFrame
    have tLayout : LayoutStable s t := by
      constructor
      · change (refreshSaved t.regs).r8 = (refreshSaved s.regs).r8; exact congrArg Regs.r8 tPres
      · change (refreshSaved t.regs).r9 = (refreshSaved s.regs).r9; exact congrArg Regs.r9 tPres
      · change (refreshSaved t.regs).r10 = (refreshSaved s.regs).r10; exact congrArg Regs.r10 tPres
      · change (refreshSaved t.regs).rsi = (refreshSaved s.regs).rsi; exact congrArg Regs.rsi tPres
      · change (refreshSaved t.regs).rsp = (refreshSaved s.regs).rsp; exact congrArg Regs.rsp tPres
    have next : t.regs.rbp.toNat = s.regs.r14.toNat + 1 := by
      rw [tRegs]
      change d.regs.r14.toNat = _
      rw [dPosition, cPosition, BitVec.toNat_add]
      change (s.regs.r14.toNat + 1) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    have sameTable : t.mem = b.mem := tMem.trans (dMem.trans cMem)
    have tPending : t.regs.r13 = s.regs.r13 := by
      change (refreshSaved t.regs).r13 = (refreshSaved s.regs).r13
      exact congrArg Regs.r13 tPres
    have tLimit : t.regs.r12 = s.regs.r12 := by
      change (refreshSaved t.regs).r12 = (refreshSaved s.regs).r12
      exact congrArg Regs.r12 tPres
    have tShiftSame : t.regs.rcx = s.regs.rcx := by
      change (refreshSaved t.regs).rcx = (refreshSaved s.regs).rcx
      exact congrArg Regs.rcx tPres
    refine ⟨t, 23, _, ran.append (lastWord.append reset), tLive, tImage, tLayout, tPres,
      ?_, .restart tPC ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ next, ?_⟩
    · rwa [sameTable]
    · rw [tLayout.size]; exact inv.count
    · rw [next, tLayout.size]; omega
    · rw [tPending, inv.pending, next]; omega
    · rw [tLimit, tLayout.size]; exact inv.limit
    · have skip : t.regs.rbx = 32 := by rw [tRegs]; rfl
      rw [next, skip]
      exact SearchCursor.start (by omega)
    · rw [tShiftSame]; exact inv.shift
    · rw [tRegs]
      change d.regs.r15.toNat < _
      rw [dHash, cShift]
      exact refresh_index_bound _ _ fit inv.shift
    · rwa [sameTable, tLayout.table, next]
    · exact firstGrants.append ((lastData.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)).append
        (resetData.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)))

end Snappy.CompressBlock.X86_64
