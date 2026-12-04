import SnappyProofs.FrameUncompress.RISCV64Schedule
import SnappyProofs.FrameUncompress.RISCV64FrontOwnership

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open Snappy.ReadLength.RISCV64 (Event site)
open SnappyProofs.RISCV64Scalar
open EthLib.Networking.Snappy SnappyReference

theorem identifierValue {p : Placement} {offset : Nat} (fits : offset + 6 ≤ p.bytes.size) :
    identifierMatch p offset 0 6 = true ↔ inputPart p offset 6 = streamIdentifier.drop 4 := by
  have count := inputPartLength fits
  have byte (i : Nat) (h : i < 6) :
      (inputPart p offset 6)[i]'(by omega) = p.bytes[offset + i]! := by
    rw [getElem!_pos _ _ (by omega)]
    simp only [inputPart, List.getElem_take, List.getElem_drop, Array.getElem_toList]
    rfl
  simp only [identifierMatch, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro fields
    apply List.ext_get
    · rw [count]
      rfl
    · intro i hi hj
      have bound : i < 6 := by omega
      change (inputPart p offset 6)[i] = (streamIdentifier.drop 4)[i]
      rw [byte i bound]
      obtain ⟨a,b,c,d,e,f,_⟩ := fields
      have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl
      · exact a
      · exact b
      · exact c
      · exact d
      · exact e
      · exact f
  · intro equal
    have same (i : Nat) (small : i < 6) :
        p.bytes[offset + i]! = identifierByte i := by
      rw [← byte i small]
      have get := congrArg (fun xs : List UInt8 => xs[i]!) equal
      rw [getElem!_pos (inputPart p offset 6) i (by omega), getElem!_pos (streamIdentifier.drop 4) i (show i < (streamIdentifier.drop 4).length from small)] at get
      exact get.trans (getElem!_pos ([115, 78, 97, 80, 112, 89] : List UInt8) i small).symm
    exact ⟨same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
      same 4 (by decide), same 5 (by decide), trivial⟩

private theorem keepFromLess {start : Invocation} {before after : CPU}
    (old : KeptOutsideFrame start before)
    (move : ∀ r : Reg, r ≠ 5 → r ≠ 6 → after.reg r = before.reg r) :
    KeptOutsideFrame start after := by
  apply old.update
  intro r kept _ _
  have different := (by decide +kernel : ∀ r, Snappy.UncompressBlock.RISCV64.PreservedRegister r →
    r ≠ 5 ∧ r ≠ 6) r kept
  exact move r different.1 different.2

theorem frontKept {start : Invocation} {before after : CPU}
    (old : KeptOutsideFrame start before) (move : FrontKeeps before after) :
    KeptOutsideFrame start after := by
  apply old.update
  intro r kept _ unsaved
  have different := (by decide +kernel : ∀ r, Snappy.UncompressBlock.RISCV64.PreservedRegister r →
    r ∉ preservedWords → r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 24 ∧ r ≠ 28) r kept unsaved
  obtain ⟨a,b,c,d,e⟩ := different
  exact move r a b c d e

def identifierAnswer (p : Placement) (used width : Nat) : Except Refusal ByteArray :=
  if width = 6 ∧ identifierMatch p (used + 4) 0 6 then .ok ByteArray.empty else .error .streamIdentifier

set_option maxRecDepth 6000 in
theorem replayIdentifier {start : Invocation} (entry : Entry start)
    {origin before : Cursor start} {used width : Nat} {old : ByteArray}
    (loop : LoopReady start origin used old)
    (keep : FrontKeeps origin.cpu before.cpu) (memory : before.memory = origin.memory)
    (pc : before.cpu.pc = start.place.code + 344#64)
    (word : (before.cpu.reg 24).toNat = width)
    (pointer : before.cpu.reg 7 = start.place.data + BitVec.ofNat 64 (used + 4))
    (fits : used + 4 + width ≤ start.place.bytes.size) (prior : List Event) :
    ∃ next : Cursor start,
      Path start.place.code (identifierPhaseTrace start.place used width) before.machine next.machine ∧
      Owned start.place prior (identifierPhaseTrace start.place used width) ∧
      AfterBody start next (used + 4 + width) old (identifierAnswer start.place used width) := by
  let p := start.place
  have regs := LoopRegs.ofFront keep
  have preserves := frontKept loop.kept keep
  obtain ⟨gated, gate, gpc, gkeep, same⟩ := identifierGate entry before pc word
  have gateOwn : Owned p prior [site p.code 344 2, site p.code 346 4] :=
    Owned.cons (wrapperFetch entry _ (by decide)) (wrapperFetch entry _ (by decide))
  have gSP := (gkeep 2 (by decide)).trans (regs.sp.trans loop.regs.stack)
  have gmem := same.trans memory
  have gPreserves := keepFromLess preserves (fun r a _ => gkeep r a)
  by_cases six : width = 6
  · rw [ite_eq_left six] at gpc
    obtain ⟨checked, read, afterPC, afterRegs, afterMem⟩ := identifierLoop entry gated (i := 0) (n := 6)
      (by decide) (by omega) gpc ((gkeep 7 (by decide)).trans pointer)
    have reads := identifierOwned entry (i := 0) (n := 6) (by decide) (by change used + 4 + 6 ≤ start.place.bytes.size; omega : used + 4 + 6 ≤ p.bytes.size)
      (prior ++ [site p.code 344 2, site p.code 346 4])
    have kept := keepFromLess gPreserves afterRegs
    have mem := afterMem.trans gmem
    by_cases matched : identifierMatch start.place (used + 4) 0 6 = true
    · rw [ite_eq_left matched] at afterPC
      have register (r : Reg) (a : r ≠ 5) (b : r ≠ 6) : checked.cpu.reg r = before.cpu.reg r :=
        (afterRegs r a b).trans (gkeep r a)
      have stable : LoopRegs before.cpu checked.cpu :=
        ⟨register 2 (by decide) (by decide), register 9 (by decide) (by decide),
          register 18 (by decide) (by decide), register 19 (by decide) (by decide),
          register 20 (by decide) (by decide), register 21 (by decide) (by decide),
          register 22 (by decide) (by decide), register 23 (by decide) (by decide)⟩
      have count := (congrArg BitVec.toNat (register 24 (by decide) (by decide))).trans word
      obtain ⟨next, advance, ready⟩ := advanceLoop entry loop checked width afterPC count fits
        (regs.trans stable) mem kept
      refine ⟨next, ?_, ?_, ?_⟩
      · simpa only [identifierPhaseTrace, ite_eq_left six, ite_eq_left matched, List.append_assoc]
          using (gate.append read).append advance
      · simpa only [identifierPhaseTrace, ite_eq_left six, ite_eq_left matched, List.append_assoc]
          using (gateOwn.append reads).append (advanceOwned entry _)
      · unfold identifierAnswer
        rw [ite_eq_left ⟨six, matched⟩]
        change LoopReady start next _ (old ++ ByteArray.empty)
        simpa using ready
    · rw [ite_eq_right matched] at afterPC
      have bad : ¬(width = 6 ∧ identifierMatch p (used + 4) 0 6 = true) := fun h => matched h.2
      refine ⟨checked, ?_, ?_, ?_⟩
      · simpa only [identifierPhaseTrace, ite_eq_left six, ite_eq_right matched, List.append_nil] using gate.append read
      · simpa only [identifierPhaseTrace, ite_eq_left six, ite_eq_right matched, List.append_nil] using gateOwn.append reads
      · unfold identifierAnswer
        rw [ite_eq_right bad]
        exact ⟨⟨(afterRegs 2 (by decide) (by decide)).trans gSP, mem.symm ▸ loop.frame, kept⟩,
          afterPC, by decide, mem.symm ▸ loop.capacity⟩
  · rw [ite_eq_right six] at gpc
    have bad : ¬(width = 6 ∧ identifierMatch p (used + 4) 0 6 = true) := fun h => six h.1
    refine ⟨gated, ?_, ?_, ?_⟩
    · simpa only [identifierPhaseTrace, ite_eq_right six, List.append_nil] using gate
    · simpa only [identifierPhaseTrace, ite_eq_right six, List.append_nil] using gateOwn
    · unfold identifierAnswer
      rw [ite_eq_right bad]
      exact ⟨⟨gSP, gmem.symm ▸ loop.frame, gPreserves⟩, gpc, by decide, gmem.symm ▸ loop.capacity⟩

end Snappy.FrameUncompress.RISCV64
