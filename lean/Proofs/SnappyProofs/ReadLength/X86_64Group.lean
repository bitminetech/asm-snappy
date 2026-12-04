import SnappyProofs.ReadLength.X86_64Scalar

namespace Snappy.ReadLength.X86_64
open X86

/-- Execute one group using the decoded branches. The program counter
selects which branch continues and whether another byte is read. -/
def executeGroup (s : Cpu) : Cpu :=
  let guarded := checked s
  if guarded.rip = s.rip + 58#64 then guarded
  else
    let latest := bumped (step loadByte guarded)
    let fifth := checkFifth latest
    let eligible := if fifth.rip = s.rip + 18#64 then checkOverflow fifth else fifth
    if eligible.rip = s.rip + 58#64 then eligible
    else
      let combined := accumulate eligible
      let decision := checkContinue combined
      if decision.rip = s.rip + 48#64 then decision else shiftMore decision

def groupFrame (s t : Cpu) : Prop :=
  t.mem = s.mem ∧ t.ms = none ∧
  t.regs.rdx = s.regs.rdx ∧ t.regs.r10 = s.regs.r10 ∧
  t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = s.regs.rsp

def groupResult (s t : Cpu) : Prop :=
  let byte := (s.mem.read (s.regs.rdx + s.regs.r9)).setWidth 64
  if s.regs.r9.toNat < s.regs.r10.toNat then
    t.regs.r9 = s.regs.r9 + 1#64 ∧
    if s.regs.rcx = 28#64 ∧ 16 ≤ byte.toNat then
      t.rip = s.rip + 58#64
    else
      t.regs.r8 = s.regs.r8 ||| ((byte &&& 0x7f#64) <<< s.regs.rcx.toNat) ∧
      if byte.toNat < 128 then t.rip = s.rip + 48#64
      else t.rip = s.rip ∧ t.regs.rcx = s.regs.rcx + 7#64
  else t.rip = s.rip + 58#64

private theorem distinctPC (pc : Val) (a b : Val) (different : a ≠ b) : pc + a ≠ pc + b :=
  fun collision => different ((BitVec.add_right_inj pc).mp collision)

set_option maxHeartbeats 2000000 in
/-- One group of the actual decoder loads a byte only after its range check
and reaches the exact continue, success, or corrupt PC. -/
theorem execute_group (s : Cpu) (running : s.ms = none)
    (shift : s.regs.rcx.toNat ≤ 28)
    (canonicalLoop : canonical s.rip = true)
    (canonicalGroup : canonical (s.rip + 23#64) = true)
    (canonicalSuccess : canonical (s.rip + 48#64) = true)
    (canonicalCorrupt : canonical (s.rip + 58#64) = true) :
    groupFrame s (executeGroup s) ∧ groupResult s (executeGroup s) := by
  have noEarly : s.rip + 5#64 ≠ s.rip + 58#64 := distinctPC _ _ _ (by decide)
  have difference : s.rip + 23#64 ≠ s.rip + 18#64 := distinctPC _ _ _ (by decide)
  have difference' : s.rip + 23#64 ≠ s.rip + 58#64 := distinctPC _ _ _ (by decide)
  have nextStep : s.rip + 43#64 ≠ s.rip + 48#64 := distinctPC _ _ _ (by decide)
  let g := checked s
  obtain ⟨gPC, gRegs, gMem, gLive⟩ := bounds_effect s running canonicalCorrupt
  by_cases extent : s.regs.r9.toNat < s.regs.r10.toNat
  · rw [ite_eq_left extent] at gPC
    have pass : g.rip ≠ s.rip + 58#64 := by rwa [gPC]
    let read := step loadByte g
    obtain ⟨rRegs, rPC, rMem, rLive⟩ := byte_effect g gLive
    let b := bumped read
    obtain ⟨bPC, bRegs, bMem, bLive⟩ := increment_effect read rLive
    let v := (s.mem.read (s.regs.rdx + s.regs.r9)).setWidth 64
    have bb : b.regs = { s.regs with rax := v, r9 := s.regs.r9 + 1#64 } := by
      rw [bRegs, rRegs, gRegs, gMem]
    have bBase : b.rip = s.rip + 13#64 := by
      rw [bPC, rPC, gPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have bMemory : b.mem = s.mem := bMem.trans (rMem.trans gMem)
    have bv : v.toNat < 256 := by
      have bounded := (s.mem.read (s.regs.rdx + s.regs.r9)).isLt
      simpa only [v, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)] using bounded
    let f := checkFifth b
    have fCanon : canonical (b.rip + 10#64) = true := by
      rw [bBase, BitVec.add_assoc]
      exact canonicalGroup
    obtain ⟨fPC, fRegs, fMem, fLive⟩ := check_fifth b bLive
      (by rw [bb]; change s.regs.rcx.toNat < 2 ^ 32; omega) fCanon
    have fPC' : f.rip = (if s.regs.rcx = 28#64 then s.rip + 18#64 else s.rip + 23#64) := by
      rw [fPC, bb, bBase, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    let a := if s.regs.rcx = 28#64 then checkOverflow f else f
    have ar : a.regs = b.regs ∧ a.mem = s.mem ∧ a.ms = none ∧
        a.rip = (if s.regs.rcx = 28#64 ∧ 16 ≤ v.toNat then s.rip + 58#64 else s.rip + 23#64) := by
      by_cases fifth : s.regs.rcx = 28#64
      · have fBase : f.rip = s.rip + 18#64 := by rw [fPC', ite_eq_left fifth]
        obtain ⟨aPC, aRegs, aMem, aLive⟩ := check_overflow f fLive
          (by rw [fRegs, bb]; change v.toNat < 2 ^ 32; omega)
          (by rw [fBase, BitVec.add_assoc]; exact canonicalCorrupt)
        have word : f.regs.rax = v := by rw [fRegs, bb]
        dsimp only [a]
        rw [ite_eq_left fifth]
        refine ⟨aRegs.trans fRegs, aMem.trans (fMem.trans bMemory), aLive, ?_⟩
        rw [aPC, word, fBase, BitVec.add_assoc, BitVec.add_assoc]
        by_cases fits : v.toNat < 16
        · have good : ¬16 ≤ v.toNat := by omega
          simp [fifth, fits, good]
        · have bad : 16 ≤ v.toNat := by omega
          simp [fifth, fits, bad]
      · have fBase : f.rip = s.rip + 23#64 := by rw [fPC', ite_eq_right fifth]
        simp only [a, ite_eq_right fifth, false_and, fifth, ite_false]
        exact ⟨fRegs, fMem.trans bMemory, fLive, fBase⟩
    obtain ⟨aRegs, aMem, aLive, aPC⟩ := ar
    have selected : executeGroup s =
        if a.rip = s.rip + 58#64 then a
        else
          let decision := checkContinue (accumulate a)
          if decision.rip = s.rip + 48#64 then decision else shiftMore decision := by
      unfold executeGroup
      simp only [ite_eq_right pass, show checked s = g from rfl]
      change (let chosen := if f.rip = s.rip + 18#64 then checkOverflow f else f
        if chosen.rip = s.rip + 58#64 then chosen else
          let decision := checkContinue (accumulate chosen)
          if decision.rip = s.rip + 48#64 then decision else shiftMore decision) = _
      have chosen : (if f.rip = s.rip + 18#64 then checkOverflow f else f) = a := by
        rw [fPC']
        by_cases fifth : s.regs.rcx = 28#64
        · simp [a, fifth]
        · simp [a, fifth, difference]
      rw [chosen]
    by_cases overflow : s.regs.rcx = 28#64 ∧ 16 ≤ v.toNat
    · rw [ite_eq_left overflow] at aPC
      rw [selected, ite_eq_left aPC]
      unfold v at overflow
      simp only [groupFrame, groupResult, ite_eq_left extent, ite_eq_left overflow]
      exact ⟨⟨aMem, aLive, by rw [aRegs, bb], by rw [aRegs, bb], by rw [aRegs, bb],
        by rw [aRegs, bb]⟩, by rw [aRegs, bb]; exact ⟨rfl, aPC⟩⟩
    · rw [ite_eq_right overflow] at aPC
      have noCorrupt : a.rip ≠ s.rip + 58#64 := by rwa [aPC]
      rw [selected, ite_eq_right noCorrupt]
      let c := accumulate a
      obtain ⟨combined, cShift, cByte, cCursor, cOut, cStack, cSrc, cTotal, cPC, cMem, cLive⟩ :=
        accumulate_effect a aLive (by rw [aRegs, bb]; exact bv) (by rw [aRegs, bb]; change s.regs.rcx.toNat < 64; omega)
      have cBase : c.rip = s.rip + 36#64 := by rw [cPC, aPC, BitVec.add_assoc]; rfl
      let d := checkContinue c
      obtain ⟨dPC, dRegs, dMem, dLive⟩ := check_continue c cLive
        (by rw [cByte, aRegs, bb]; change v.toNat < 2 ^ 32; omega)
        (by rw [cBase, BitVec.add_assoc]; exact canonicalSuccess)
      have finalMem : d.mem = s.mem := dMem.trans (cMem.trans aMem)
      have dV : d.regs.rax = v := by rw [dRegs, cByte, aRegs, bb]
      have dX : d.regs.rcx = s.regs.rcx := by rw [dRegs, cShift, aRegs, bb]
      have dN : d.regs.r9 = s.regs.r9 + 1#64 := by rw [dRegs, cCursor, aRegs, bb]
      have dLength : d.regs.r8 = s.regs.r8 ||| ((v &&& 127#64) <<< s.regs.rcx.toNat) := by
        rw [dRegs, combined, aRegs, bb]
      have dSource : d.regs.rdx = s.regs.rdx := by rw [dRegs, cSrc, aRegs, bb]
      have dTotal : d.regs.r10 = s.regs.r10 := by rw [dRegs, cTotal, aRegs, bb]
      have dOutput : d.regs.rsi = s.regs.rsi := by rw [dRegs, cOut, aRegs, bb]
      have dStack : d.regs.rsp = s.regs.rsp := by rw [dRegs, cStack, aRegs, bb]
      rw [cByte, aRegs, bb] at dPC
      change d.rip = (if v.toNat < 128 then c.rip + 12#64 else c.rip + 7#64) at dPC
      rw [cBase, BitVec.add_assoc, BitVec.add_assoc] at dPC
      change groupFrame s (if d.rip = s.rip + 48#64 then d else shiftMore d) ∧
        groupResult s (if d.rip = s.rip + 48#64 then d else shiftMore d)
      by_cases last : v.toNat < 128
      · rw [ite_eq_left last] at dPC
        have done : d.rip = s.rip + 48#64 := dPC
        unfold v at overflow last
        simp only [ite_eq_left done, groupFrame, groupResult, ite_eq_left extent,
          ite_eq_right overflow, ite_eq_left last]
        exact ⟨⟨finalMem, dLive, dSource, dTotal, dOutput, dStack⟩, dN, dLength, done⟩
      · rw [ite_eq_right last] at dPC
        have continued : d.rip = s.rip + 43#64 := dPC
        have back : d.rip ≠ s.rip + 48#64 := by rwa [continued]
        unfold v at overflow last
        simp only [ite_eq_right back, groupFrame, groupResult, ite_eq_left extent,
          ite_eq_right overflow, ite_eq_right last]
        obtain ⟨againPC, againRegs, againMem, againLive⟩ := back_edge d dLive
          (by rw [dX]; omega)
          (by rw [continued, BitVec.add_assoc]; simpa only [show 43#64 + (-43#64) = 0#64 by decide +kernel, BitVec.add_zero] using canonicalLoop)
        refine ⟨⟨againMem.trans finalMem, againLive, by rw [againRegs]; exact dSource,
          by rw [againRegs]; exact dTotal, by rw [againRegs]; exact dOutput,
          by rw [againRegs]; exact dStack⟩, by rw [againRegs]; exact dN,
          by rw [againRegs]; exact dLength, ?_, by rw [againRegs]; simp [dX]⟩
        rw [againPC, continued, BitVec.add_assoc]
        simp only [show 43#64 + (-43#64) = 0#64 by decide +kernel, BitVec.add_zero]
  · rw [ite_eq_right extent] at gPC
    have selected : executeGroup s = g := by
      unfold executeGroup
      exact ite_eq_left gPC
    rw [selected]
    simp only [groupFrame, groupResult, ite_eq_right extent]
    exact ⟨⟨gMem, gLive, by rw [gRegs], by rw [gRegs], by rw [gRegs], by rw [gRegs]⟩, gPC⟩

end Snappy.ReadLength.X86_64
