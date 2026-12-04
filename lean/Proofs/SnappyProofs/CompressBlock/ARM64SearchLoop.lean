import SnappyProofs.CompressBlock.ARM64ProbeLayout

namespace Snappy.CompressBlock.ARM64
open Arm64

private theorem probe_exit {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 112#64)
    (past : (s.readReg64 .x8).toNat < (nextProbe s).toNat) :
    ∃ st, CountedSteps base s st 6 ∧ st.pc = base + 0x228#64 ∧
      st.mem = s.mem ∧ st.status = .Running ∧ ProbeFrame s st := by
  obtain ⟨advanced, a, pcA, memA, runA, _, _, nextA, _, limitA, frameA, _⟩ :=
    search_advance loaded running pc
  have image : HasImage base advanced.mem := by rwa [memA]
  obtain ⟨st, b, memB, runB, regsB, pcB⟩ := search_guard image runA pcA
  have checked : (advanced.readReg64 .x8).toNat < (advanced.readReg64 .x14).toNat := by
    rw [limitA, nextA]
    exact past
  rw [ite_eq_left checked] at pcB
  exact ⟨st, a.append b, pcB, memB.trans memA, runB, frameA.trans (ProbeFrame.ofRegisters regsB)⟩

private theorem next_probe_nat {s : State} (fit : (s.readReg64 .x14).toNat + (s.readReg64 .x13).toNat / 32 < 2 ^ 64) :
    (nextProbe s).toNat = (s.readReg64 .x14).toNat + (s.readReg64 .x13).toNat / 32 := by
  unfold nextProbe
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt fit]

def OutsideTableFrame (slots : Nat) (table : Addr) (m n : Memory) : Prop :=
  ∀ loc, (∀ i < slots, ∀ k < 2, loc ≠ slotAddress table i + BitVec.ofNat 64 k) →
    n.cells loc = m.cells loc

theorem OutsideTableFrame.trans {table : Addr} {slots : Nat} {m n t : Memory}
    (a : OutsideTableFrame slots table m n) (b : OutsideTableFrame slots table n t) :
    OutsideTableFrame slots table m t :=
  fun p outside => (b p outside).trans (a p outside)

/-- The hash scan runs to a four-byte match or the checked final-literal
branch. Every failed probe strictly increases the input position. -/
theorem search_loop {base : Addr} {s : State} {level : Nat}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 112#64)
    (levelFits : level ≤ 6)
    (lengthFits : (s.readReg64 .x4).toNat ≤ 65536)
    (cursorFits : (s.readReg64 .x14).toNat ≤ (s.readReg64 .x4).toNat)
    (pending : (s.readReg64 .x9).toNat < (s.readReg64 .x14).toNat)
    (margin : (s.readReg64 .x8).toNat = (s.readReg64 .x4).toNat - 15)
    (shape : SearchCursor (s.readReg64 .x14).toNat (s.readReg64 .x13).toNat)
    (levelShift : (s.readReg32 .x6).toNat = tableShift level)
    (multiplier : s.readReg32 .x12 = hashMultiplier)
    (hashFits : (s.readReg64 .x11).toNat < tableCapacity level)
    (layout : ProbeLayout base s.mem (s.readReg64 .x3) (s.readReg64 .x1)
      (s.readReg64 .x4).toNat (tableCapacity level))
    (table : PriorTable s.mem (s.readReg64 .x1) (tableCapacity level) (s.readReg64 .x14).toNat) :
    ∃ st, Within base s st (15 * ((s.readReg64 .x4).toNat - (s.readReg64 .x14).toNat) + 6) ∧ st.status = .Running ∧ ProbeFrame s st ∧
      HasImage base st.mem ∧ ProbeLayout base st.mem (s.readReg64 .x3) (s.readReg64 .x1)
        (s.readReg64 .x4).toNat (tableCapacity level) ∧
      OutsideTableFrame (tableCapacity level) (s.readReg64 .x1) s.mem st.mem ∧
      (st.pc = base + 0x228#64 ∨
        st.pc = base + 172#64 ∧
        (s.readReg64 .x9).toNat < (st.readReg64 .x10).toNat ∧
        PriorTable st.mem (s.readReg64 .x1) (tableCapacity level) ((st.readReg64 .x10).toNat + 1) ∧
        (st.readReg64 .x15).toNat < (st.readReg64 .x10).toNat ∧
        (st.readReg64 .x10).toNat + 4 ≤ (s.readReg64 .x4).toNat ∧
        st.mem.read32 (s.readReg64 .x3 + st.readReg64 .x10) =
          st.mem.read32 (s.readReg64 .x3 + st.readReg64 .x15)) := by
  generalize measure : (s.readReg64 .x4).toNat - (s.readReg64 .x14).toNat = fuel
  induction fuel using Nat.strongRecOn generalizing s with
  | _ fuel ih =>
    let position := (s.readReg64 .x14).toNat
    let earlier := (probeCandidate s).toNat
    let skip := (s.readReg64 .x13).toNat
    let len := (s.readReg64 .x4).toNat
    have ⟨nextFit, skipFit⟩ := shape.retirement_fits cursorFits lengthFits
    have nextValue : (nextProbe s).toNat = position + skip / 32 := next_probe_nat nextFit
    have progress : position < (nextProbe s).toNat := by rw [nextValue]; exact shape.progress
    by_cases inRange : (nextProbe s).toNat ≤ (s.readReg64 .x8).toNat
    · have candidatePrior : earlier < position := by
        unfold earlier position
        rw [candidate_value]
        exact table _ hashFits
      have withinMargin : (nextProbe s).toNat ≤ len - 15 := by rw [← margin]; exact inRange
      have ⟨nextBytes, activeBytes, candidateBytes, activeFits⟩ :=
        probe_access lengthFits progress withinMargin candidatePrior
      have grant := probeAccess_of_layout layout hashFits activeBytes nextBytes candidateBytes
      have outside : OutsideCode base (hashSlot s) := by
        rw [hash_slot_address]
        have h := layout.codeSafe _ hashFits 0 (by decide)
        simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h
      have outsideNext : OutsideCode base (hashSlot s + 1#64) := by
        rw [hash_slot_address]
        exact layout.codeSafe _ hashFits 1 (by decide)
      have shiftFits : (s.readReg32 .x6).toNat < 32 := by
        rw [levelShift]
        unfold tableShift
        omega
      obtain ⟨st, execution, live, mem, current, next, skipN, candidate, hash, context, nextPC⟩ :=
        probe_iteration loaded running pc inRange multiplier shiftFits grant outside outsideNext
      have image : HasImage base st.mem := by
        rw [mem]
        exact probe_preserves_image loaded outside outsideNext
      have layoutAtEntry : ProbeLayout base st.mem (s.readReg64 .x3) (s.readReg64 .x1)
          (s.readReg64 .x4).toNat (tableCapacity level) := by
        rw [mem, probe_memory_writes_slot]
        exact layout.afterHalf _ _
      have frame : OutsideTableFrame (tableCapacity level) (s.readReg64 .x1) s.mem st.mem := by
        intro loc away
        rw [mem, probe_memory_writes_slot]
        exact write_half_outside _ _ _ _ (away _ hashFits)
      by_cases matchFound : probeMatches s
      · rw [ite_eq_left matchFound] at nextPC
        refine ⟨st, execution.within.weaken (by omega), live, context, image, layoutAtEntry, frame,
          Or.inr ⟨nextPC, ?_, ?_, ?_, ?_, ?_⟩⟩
        · rwa [current]
        · rw [mem, probe_memory_writes_slot, current]
          exact update_prior table (tableCapacity_bounds levelFits).2 hashFits activeFits (by omega)
        · rw [candidate, current]
          exact candidatePrior
        · rw [current]
          exact activeBytes
        · rw [mem, current, candidate]
          exact matchFound
      · rw [ite_eq_right matchFound] at nextPC
        have size : (st.readReg64 .x4).toNat ≤ 65536 := by rwa [context.length]
        have bounded : (st.readReg64 .x14).toNat ≤ (st.readReg64 .x4).toNat := by
          rw [next, context.length]
          omega
        have margin' : (st.readReg64 .x8).toNat = (st.readReg64 .x4).toNat - 15 := by
          rwa [context.limit, context.length]
        have reducedFuel : (st.readReg64 .x4).toNat - (st.readReg64 .x14).toNat < fuel := by
          rw [context.length, next]
          omega
        have shape' : SearchCursor (st.readReg64 .x14).toNat (st.readReg64 .x13).toNat := by
          rw [next, nextValue, skipN, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            Nat.mod_eq_of_lt skipFit]
          exact shape.step
        have shift' : (st.readReg32 .x6).toNat = tableShift level := by
          change ((st.readReg64 .x6).truncate 32).toNat = _
          rw [context.shift]
          exact levelShift
        have mul' : st.readReg32 .x12 = hashMultiplier := by
          change (st.readReg64 .x12).truncate 32 = _
          rw [context.multiplier]
          exact multiplier
        have hash' : (st.readReg64 .x11).toNat < tableCapacity level := by
          rw [hash, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), levelShift]
          exact hashIndex_bounded _ levelFits
        have layout' : ProbeLayout base st.mem (st.readReg64 .x3) (st.readReg64 .x1)
            (st.readReg64 .x4).toNat (tableCapacity level) := by
          rw [context.source, context.scratch, context.length]
          exact layoutAtEntry
        have table' : PriorTable st.mem (st.readReg64 .x1) (tableCapacity level) (st.readReg64 .x14).toNat := by
          rw [mem, probe_memory_writes_slot, context.scratch, next]
          exact update_prior table (tableCapacity_bounds levelFits).2 hashFits activeFits progress
        have pending' : (st.readReg64 .x9).toNat < (st.readReg64 .x14).toNat := by
          rw [context.emitStart, next]
          omega
        obtain ⟨final, rest, finalRun, finalContext, finalImage, finalLayout, finalFrame, outcome⟩ :=
          ih _ reducedFuel image live nextPC size bounded pending' margin' shape' shift' mul' hash' layout' table' rfl
        rw [context.source, context.scratch, context.length] at finalLayout
        rw [context.scratch] at finalFrame
        refine ⟨final, (execution.within.append rest).weaken (by omega), finalRun, context.trans finalContext, finalImage,
          finalLayout, frame.trans finalFrame, ?_⟩
        simpa only [context.source, context.length, context.scratch, context.emitStart] using outcome
    · obtain ⟨st, execution, finalPC, memory, finalRun, frame⟩ := probe_exit loaded running pc (by omega)
      refine ⟨st, execution.within.weaken (by omega), finalRun, frame, ?_, ?_, ?_, Or.inl finalPC⟩
      · rwa [memory]
      · rwa [memory]
      · intro loc _
        rw [memory]

end Snappy.CompressBlock.ARM64
