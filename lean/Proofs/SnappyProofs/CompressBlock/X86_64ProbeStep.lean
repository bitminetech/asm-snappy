import SnappyProofs.CompressBlock.X86_64CandidateTable
import SnappyProofs.CompressBlock.X86_64ProbeAdvance
import SnappyProofs.CompressBlock.SearchSchedule

namespace Snappy.CompressBlock.X86_64

open X86

def probeSaved (r : Regs) : Regs :=
  (((((r.set .rax 0).set .rbx 0).set .rbp 0).set .rdi 0).set .r14 0).set .r15 0

def nextProbePosition (s : Cpu) : Val :=
  s.regs.rbp + (s.regs.rbx >>> (5 : Nat))

def nextProbeSkip (s : Cpu) : Val :=
  s.regs.rbx + (s.regs.rbx >>> (5 : Nat))

def TableCodeSeparate (base table : Val) (slots : Nat) : Prop :=
  ∀ i < 864, ∀ slot < slots, ¬ContainsByte (tableEntry table slot) 2 (base + BitVec.ofNat 64 i)

def OutsideTable (table : Val) (slots : Nat) (loc : Val) : Prop :=
  ∀ i < slots, ¬ContainsByte (tableEntry table i) 2 loc

def OutsideTableFrame (table : Val) (slots : Nat) (m n : Mem) : Prop :=
  ∀ loc, OutsideTable table slots loc → n.read loc = m.read loc

theorem OutsideTableFrame.trans {table : Val} {slots : Nat} {m n t : Mem}
    (a : OutsideTableFrame table slots m n) (b : OutsideTableFrame table slots n t) :
    OutsideTableFrame table slots m t :=
  fun p outside => (b p outside).trans (a p outside)

def sourceDword (m : Mem) (input position : Val) : Val :=
  m.readSize .d (input + position)

theorem search_next_nat {s : Cpu} (shape : SearchCursor s.regs.rbp.toNat s.regs.rbx.toNat)
    (within : s.regs.rbp.toNat ≤ s.regs.r9.toNat) (fits : s.regs.r9.toNat ≤ 65536) :
    (nextProbePosition s).toNat = s.regs.rbp.toNat + s.regs.rbx.toNat / 32 ∧
      (nextProbeSkip s).toNat = s.regs.rbx.toNat + s.regs.rbx.toNat / 32 := by
  have ⟨next, skip⟩ := shape.retirement_fits within fits
  constructor
  · unfold nextProbePosition
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt next]
  · unfold nextProbeSkip
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt skip]

structure ProbeState (s : Cpu) (level : Nat) : Prop where
  length : s.regs.r9.toNat ≤ 65536
  cursor : s.regs.rbp.toNat ≤ s.regs.r9.toNat
  pending : s.regs.r13.toNat < s.regs.rbp.toNat
  margin : s.regs.r12.toNat = s.regs.r9.toNat - 15
  schedule : SearchCursor s.regs.rbp.toNat s.regs.rbx.toNat
  shift : s.regs.rcx.toNat = tableShift level
  hash : s.regs.r15.toNat < tableCapacity level
  prior : PriorTable s.mem s.regs.rsi (tableCapacity level) s.regs.rbp.toNat

private theorem stableSource {s t : Cpu} (regs : probeSaved t.regs = probeSaved s.regs) : t.regs.r8 = s.regs.r8 := by
  change (probeSaved t.regs).r8 = (probeSaved s.regs).r8
  exact congrArg Regs.r8 regs

private theorem stableLength {s t : Cpu} (regs : probeSaved t.regs = probeSaved s.regs) : t.regs.r9 = s.regs.r9 := by
  change (probeSaved t.regs).r9 = (probeSaved s.regs).r9
  exact congrArg Regs.r9 regs

private theorem stableTable {s t : Cpu} (regs : probeSaved t.regs = probeSaved s.regs) : t.regs.rsi = s.regs.rsi := by
  change (probeSaved t.regs).rsi = (probeSaved s.regs).rsi
  exact congrArg Regs.rsi regs

private theorem stableLimit {s t : Cpu} (regs : probeSaved t.regs = probeSaved s.regs) : t.regs.r12 = s.regs.r12 := by
  change (probeSaved t.regs).r12 = (probeSaved s.regs).r12
  exact congrArg Regs.r12 regs

private theorem stablePending {s t : Cpu} (regs : probeSaved t.regs = probeSaved s.regs) : t.regs.r13 = s.regs.r13 := by
  change (probeSaved t.regs).r13 = (probeSaved s.regs).r13
  exact congrArg Regs.r13 regs

private theorem stableShift {s t : Cpu} (regs : probeSaved t.regs = probeSaved s.regs) : t.regs.rcx = s.regs.rcx := by
  change (probeSaved t.regs).rcx = (probeSaved s.regs).rcx
  exact congrArg Regs.rcx regs

inductive ProbeResult (base : Val) (level : Nat) (s t : Cpu) : Nat → Prop where
  | exhausted (pc : t.rip = base + 570#64) : ProbeResult base level s t 7
  | found (pc : t.rip = base + 190#64)
      (pending : s.regs.r13.toNat < t.regs.r14.toNat)
      (precedes : t.regs.rdi.toNat < t.regs.r14.toNat)
      (inside : t.regs.r14.toNat + 4 ≤ s.regs.r9.toNat)
      (equal : sourceDword t.mem s.regs.r8 t.regs.r14 = sourceDword t.mem s.regs.r8 t.regs.rdi)
      (prior : PriorTable t.mem s.regs.rsi (tableCapacity level) (t.regs.r14.toNat + 1)) :
      ProbeResult base level s t 16
  | advance (pc : t.rip = base + 129#64) (invariant : ProbeState t level)
      (progress : s.regs.rbp.toNat < t.regs.rbp.toNat) :
      ProbeResult base level s t 16

def ProbeReads (s : Cpu) (level : Nat) (loc : Val) : Prop :=
  ContainsByte s.regs.r8 s.regs.r9.toNat loc ∨
    ContainsByte s.regs.rsi (2 * tableCapacity level) loc

def ProbeWrites (s : Cpu) (level : Nat) (loc : Val) : Prop :=
  ContainsByte s.regs.rsi (2 * tableCapacity level) loc

private theorem clip_source_word {addr base position : Val} {length : Nat}
    (inside : position.toNat + 4 ≤ length)
    (observed : ContainsByte (base + position) 4 addr) : ContainsByte base length addr := by
  apply ContainsByte.shiftInto (start := position.toNat) _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact observed

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
/-- One checked search iteration either falls into the final literal,
finds a valid predecessor, or advances the search invariant. -/
theorem search_iteration {s : Cpu} {base : Val} {level : Nat}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 129#64)
    (levelFits : level ≤ 6) (inv : ProbeState s level)
    (tableCode : TableCodeSeparate base s.regs.rsi (tableCapacity level))
    (canonicalTail : canonical (base + 570#64) = true)
    (canonicalLoop : canonical (base + 129#64) = true) :
    ∃ t n trace, Prefix base s t n trace ∧ t.ms = none ∧ ImageLoaded base t.mem ∧
      probeSaved t.regs = probeSaved s.regs ∧ OutsideTableFrame s.regs.rsi (tableCapacity level) s.mem t.mem ∧
      ProbeResult base level s t n ∧ DataTrace (ProbeReads s level) (ProbeWrites s level) trace := by
  obtain ⟨a, first, checked, aLive, aMem, aCurrent, aNext, aSkip, aHash, aLimit, aPC, aRegs, setupTrace⟩ :=
    advance_probe image live pc canonicalTail
  have aImage : ImageLoaded base a.mem := by rwa [aMem]
  have aSaved : probeSaved a.regs = probeSaved s.regs := by rw [aRegs]; rfl
  have ⟨next, skip⟩ := search_next_nat inv.schedule inv.cursor inv.length
  have progresses : s.regs.rbp.toNat < (nextProbePosition s).toNat := by rw [next]; exact inv.schedule.progress
  have nextShape : a.regs.rbp = nextProbePosition s := aNext
  have aSlot : slotAddress a .r15 = tableEntry s.regs.rsi s.regs.r15.toNat := by
    rw [addressed_entry]
    change tableEntry a.regs.rsi a.regs.r15.toNat = _
    rw [stableTable aSaved, aHash]
  have aCode : ∀ i < 864, ¬ContainsByte (slotAddress a .r15) 2 (base + BitVec.ofNat 64 i) := by
    rw [aSlot]
    exact fun i hi => tableCode i hi _ inv.hash
  change a.rip = base + (if s.regs.r12.toNat < (nextProbePosition s).toNat then 570#64 else 155#64) at aPC
  by_cases ended : s.regs.r12.toNat < (nextProbePosition s).toNat
  · rw [ite_eq_left ended] at aPC
    exact ⟨a, 7, first, checked, aLive, aImage, aSaved, fun _ _ => by rw [aMem], .exhausted aPC,
      setupTrace.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)⟩
  · rw [ite_eq_right ended] at aPC
    have aShift : a.regs.rcx.toNat < 32 := by
      rw [stableShift aSaved, inv.shift]
      unfold tableShift
      omega
    obtain ⟨t, second, probed, tLive, tMem, tRegs, tPC, bodyTrace⟩ :=
      candidate_probe_body aImage aPC aLive aShift canonicalLoop aCode
    have tImage : ImageLoaded base t.mem := by rw [tMem]; exact image_after_slot aImage aCode
    have tSaved : probeSaved t.regs = probeSaved s.regs := by
      rw [tRegs]
      exact aSaved
    have tableWrite : t.mem = s.mem.writeSize .w (tableEntry s.regs.rsi s.regs.r15.toNat)
        (Value.trunc .w s.regs.rbp) := by
      rw [tMem, probeSlotMemory, aSlot, aMem, aCurrent]
    have tableFrame : OutsideTableFrame s.regs.rsi (tableCapacity level) s.mem t.mem := by
      intro loc away
      rw [tableWrite]
      exact preserve_read_outside_writeN _ _ _ _ _ (away _ inv.hash)
    have predecessor : (probePredecessor a).toNat < s.regs.rbp.toNat := by
      rw [probePredecessor_value, stableTable aSaved, aHash, aMem]
      exact inv.prior _ inv.hash
    have limited : (nextProbePosition s).toNat ≤ s.regs.r9.toNat - 15 := by
      rw [← inv.margin]
      omega
    have ⟨nextRead, currentRead, previousRead, smallPos⟩ := probe_access inv.length progresses limited predecessor
    have currentPos : t.regs.r14 = s.regs.rbp := by
      rw [tRegs]
      exact aCurrent
    have priorPos : t.regs.rdi = probePredecessor a := by rw [tRegs]; rfl
    have nextPos : t.regs.rbp = nextProbePosition s := by rw [tRegs]; exact nextShape
    have skipPos : t.regs.rbx = nextProbeSkip s := by rw [tRegs]; exact aSkip
    have capacity := (tableCapacity_bounds levelFits).2
    have updated {p : Nat} (after : s.regs.rbp.toNat < p) :
        PriorTable t.mem s.regs.rsi (tableCapacity level) p := by
      rw [tableWrite]
      exact table_update_prior (fun i hi => Nat.lt_trans (inv.prior i hi) after) capacity inv.hash smallPos after
    refine ⟨t, 16, first ++ second, checked.append probed, tLive, tImage, tSaved, tableFrame, ?_, ?_⟩
    · by_cases equal : probeWord a a.regs.r14 = probeWord a (probePredecessor a)
      · rw [ite_eq_left equal] at tPC
        refine .found tPC (by rw [currentPos]; exact inv.pending) (by rwa [currentPos, priorPos]) (by rwa [currentPos]) ?_ ?_
        · rw [currentPos, priorPos, ← aCurrent, ← stableSource aSaved, tMem]
          exact equal
        · rw [currentPos]
          exact updated (by omega)
      · rw [ite_eq_right equal] at tPC
        refine .advance tPC ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by rwa [nextPos])
        · rw [stableLength tSaved]; exact inv.length
        · rw [nextPos, stableLength tSaved]
          omega
        · rw [stablePending tSaved, nextPos]
          exact Nat.lt_trans inv.pending progresses
        · rw [stableLimit tSaved, stableLength tSaved]; exact inv.margin
        · rw [nextPos, skipPos, next, skip]
          exact inv.schedule.step
        · rw [stableShift tSaved]; exact inv.shift
        · rw [tRegs]
          change (nextProbeIndex a).toNat < _
          unfold nextProbeIndex
          rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), stableShift aSaved, inv.shift]
          exact hashWord_bound _ levelFits
        · rw [stableTable tSaved, nextPos]
          exact updated progresses
    · have tableTouch {loc : Val} (touch : ContainsByte (slotAddress a .r15) 2 loc) :
          ProbeWrites s level loc := by
        rw [aSlot, tableEntry] at touch
        exact touch.shiftInto (by have mapped := inv.hash; omega)
      have inputTouch {loc : Val} {position : Val} (inside : position.toNat + 4 ≤ s.regs.r9.toNat)
          (touch : ContainsByte (a.regs.r8 + position) 4 loc) : ProbeReads s level loc := by
        rw [stableSource aSaved] at touch
        exact .inl (clip_source_word inside touch)
      apply DataTrace.append
      · exact setupTrace.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)
      · apply bodyTrace.weaken
        · rintro loc (table | next | current | prior)
          · exact .inr (tableTouch table)
          · exact inputTouch (by rwa [aNext]) next
          · exact inputTouch (by rwa [aCurrent]) current
          · exact inputTouch previousRead prior
        · exact fun _ slot => tableTouch slot

end Snappy.CompressBlock.X86_64
