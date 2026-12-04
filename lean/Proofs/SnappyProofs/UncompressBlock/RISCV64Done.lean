import SnappyProofs.UncompressBlock.RISCV64LiteralElement

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterBranch afterBranchView)

structure Done (call : Invocation) (next : View) (answer : Option ByteArray) : Prop where
  live : Live call next
  returnPC : next.registers.pc = call.start.registers.reg 1
  abi : ∀ r, PreservedRegister r → next.registers.reg r = call.start.registers.reg r
  status : next.registers.reg 10 = statusValue answer.isSome
  output : ∀ bytes, answer = some bytes → ByteView next.memory call.place.output.base bytes

theorem replay_refusal {call : Invocation} {current : View}
    (entry : Entry call) (refusal : AtRefusal call current) :
    ∃ next trace, trace.length = 2 ∧ trace = statusSchedule call.place.code false ∧ ScopedPath call.place trace current.machine next.machine ∧ Done call next none := by
  obtain ⟨pc, live, abi⟩ := refusal
  obtain ⟨next, trace, size, schedule, path, live, ret, status, _, kept⟩ :=
    replay_status false entry live pc (abi 1 (.inl rfl))
  refine ⟨next, trace, size, schedule, path, ⟨live, ret, ?_, status, by simp⟩⟩
  intro r saved
  have other : r ≠ 10 := fun eq => (show ¬PreservedRegister 10 from by decide) (eq ▸ saved)
  exact (kept r other).trans (abi r saved)

private theorem endEncoding :
    AtEncoding 14 4 (.BTYPE (276, .Regidx 13, .Regidx 12, .BGEU)) :=
  ⟨rfl, rfl, rfl, rfl⟩

def finalAnswer (call : Invocation) (produced : ByteArray) : Option ByteArray :=
  if produced.size = call.place.output.size then some produced else none

theorem replay_exhausted {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (loop : LoopEntry call current consumed produced)
    (done : consumed = call.place.source.size) :
    ∃ next trace, trace.length = 4 ∧ trace = [scheduled call.place.code 14, scheduled call.place.code 290] ++
      statusSchedule call.place.code (decide (produced.size = call.place.output.size)) ∧ ScopedPath call.place trace current.machine next.machine ∧
      Done call next (finalAnswer call produced) := by
  obtain ⟨p, pc⟩ := loop
  have target : current.registers.pc + (276 : BitVec 13).signExtend 64 = addressAt call.place.code 290 := by
    rw [pc]
    exact address_add _ 14 276
  have branch := replay_branch 12 13 276 .BGEU endEncoding entry p.machine pc
    (evenAt entry target (by decide))
  have source : current.registers.reg 12 = current.registers.reg 13 := by
    rw [p.source, p.inputEnd, done]
  have yes : branchTaken .BGEU (current.registers.reg 12) (current.registers.reg 13) = true := by
    unfold branchTaken
    rw [source, decide_eq_true (Nat.le_refl _)]
  dsimp only at branch
  rw [yes] at branch
  let mid : View := ⟨afterBranch current.machine current.registers true 276,
    afterBranchView current.registers true 276, current.memory⟩
  have endPC : mid.registers.pc = addressAt call.place.code 290 := target
  have midLive : Live call mid := branch.2
  obtain ⟨next, tail, size, tailSchedule, returned, nextLive, ret, status, sameMemory, sameRegisters⟩ :=
    replay_finish entry midLive endPC p.link
  have equalWord : (mid.registers.reg 16 == mid.registers.reg 15) = (finalAnswer call produced).isSome := by
    change (current.registers.reg 16 == current.registers.reg 15) = _
    rw [p.output, p.outputEnd]
    unfold finalAnswer
    by_cases matchesSize : produced.size = call.place.output.size
    · rw [matchesSize, ite_eq_left rfl, beq_self_eq_true]
      rfl
    · have different : addressAt call.place.output.base produced.size ≠
        addressAt call.place.output.base call.place.output.size := by
        intro same
        have numeric := congrArg BitVec.toNat same
        rw [address_nat _ _ (by have := p.outputBound; have := entry.outputEnd; omega),
          address_nat _ _ entry.outputEnd] at numeric
        exact matchesSize (by omega)
      rw [ite_eq_right matchesSize]
      cases h : (addressAt call.place.output.base produced.size == addressAt call.place.output.base call.place.output.size)
      · rfl
      · exact False.elim (different (beq_iff_eq.mp h))
  have finalBool : (finalAnswer call produced).isSome = decide (produced.size = call.place.output.size) := by
    unfold finalAnswer
    by_cases h : produced.size = call.place.output.size
    · rw [ite_eq_left h, decide_eq_true h]
      rfl
    · rw [ite_eq_right h, decide_eq_false h]
      rfl
  refine ⟨next, _, by simp [size], ?_, branch.1.append returned, ⟨nextLive, ret, ?_, ?_, ?_⟩⟩
  · rw [scheduled_at (data := []) pc (by rw [endEncoding.exact]; rfl), tailSchedule, equalWord, finalBool]
    rfl
  · intro r saved
    have other : r ≠ 10 := fun eq => (show ¬PreservedRegister 10 from by decide) (eq ▸ saved)
    exact (sameRegisters r other).trans (p.abi r saved)
  · rwa [equalWord] at status
  · intro bytes equality
    unfold finalAnswer at equality
    split at equality
    · injection equality with same
      subst bytes
      rw [sameMemory]
      exact p.initialized
    · contradiction

end Snappy.UncompressBlock.RISCV64
