import SnappyProofs.UncompressBlock.RISCV64MatchStart

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterBranch afterBranchView)
open EthLib.Networking.Snappy

def matchSchedule (place : Placement) (produced length offset : Nat) : List Event :=
  [scheduled place.code 244] ++
    if 0 < offset then
      rangeSchedule place.code .copyOffset ++
        if offset ≤ produced then
          rangeSchedule place.code .copyOutput ++
            if produced + length ≤ place.output.size then
              [scheduled place.code 264] ++ transferSchedule place.code .copy
                (addressAt place.output.base (produced - offset)) (addressAt place.output.base produced) length ++
                [scheduled place.code 288]
            else []
        else []
    else []

theorem replay_match_guard {call : Invocation} {current : View} {consumed length offset : Nat}
    {produced : ByteArray} (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 244)
    (countWord : current.registers.reg 6 = BitVec.ofNat 64 length)
    (offsetWord : current.registers.reg 28 = BitVec.ofNat 64 offset)
    (lengthBound : length < 2 ^ 64) (offsetBound : offset < 2 ^ 64) :
    ∃ next trace, trace = matchSchedule call.place produced.size length offset ∧ ScopedPath call.place trace current.machine next.machine ∧
      (if 0 < offset ∧ offset ≤ produced.size ∧ produced.size + length ≤ call.place.output.size then
        trace.length = 7 * length + 8 ∧
          ∃ result, copyBytes produced offset length = .ok result ∧ LoopEntry call next consumed result
      else trace.length ≤ 5 ∧ AtRefusal call next) := by
  have target : current.registers.pc + (54 : BitVec 13).signExtend 64 = addressAt call.place.code 298 := by
    rw [pc]
    exact address_add _ 244 54
  let zero := branchTaken .BEQ (current.registers.reg 28) (current.registers.reg 0)
  let initial : View := ⟨afterBranch current.machine current.registers zero 54,
    afterBranchView current.registers zero 54, current.memory⟩
  have branch := replay_branch 28 0 54 .BEQ (offset := 244) ⟨rfl, rfl, rfl, rfl⟩ entry p.machine pc
    (evenAt entry target (by decide))
  have live : Live call initial := branch.2
  have first : Position call initial consumed produced := p.same live rfl (fun _ _ => rfl)
  have word : (current.registers.reg 28).toNat = offset := by
    rw [offsetWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetBound]
  have zeroValue : zero = decide (offset = 0) := by
    unfold zero branchTaken
    change (current.registers.reg 28 == 0#64) = _
    by_cases absent : offset = 0
    · have isZero : current.registers.reg 28 = 0#64 := by apply BitVec.eq_of_toNat_eq; exact word.trans absent
      rw [isZero, decide_eq_true absent]
      rfl
    · have isNotZero : current.registers.reg 28 ≠ 0#64 :=
        fun same => absent (word.symm.trans (congrArg BitVec.toNat same))
      rw [decide_eq_false absent]
      cases h : (current.registers.reg 28 == 0#64)
      · rfl
      · exact False.elim (isNotZero (beq_iff_eq.mp h))
  have beginEvent := scheduled_at (data := []) pc rfl
  by_cases absent : offset = 0
  · have denied : ¬(0 < offset ∧ offset ≤ produced.size ∧ produced.size + length ≤ call.place.output.size) := by
      simp [absent]
    have rejectPC : initial.registers.pc = addressAt call.place.code 298 := by
      change (if zero then current.registers.pc + 54#64 else current.registers.pc + 4#64) = _
      rw [zeroValue, decide_eq_true absent]
      exact target
    exact ⟨initial, _, by simp [matchSchedule, absent, beginEvent], branch.1, by rw [ite_eq_right denied]; exact ⟨by change 1 ≤ 5; decide, rejectPC, live, first.abi⟩⟩
  · have firstPC : initial.registers.pc = addressAt call.place.code 248 := by
      change (if zero then current.registers.pc + 54#64 else current.registers.pc + 4#64) = _
      rw [zeroValue, decide_eq_false absent, pc]
      exact address_add _ 244 4
    obtain ⟨offsetChecked, offsetTrace, guardOffset⟩ := replay_range .copyOffset entry live firstPC
    have offsetPosition := first.after_range guardOffset
    have limitOffset : RangeCheck.copyOffset.refuses initial.registers ↔ produced.size < offset := by
      change (initial.registers.reg 16 - initial.registers.reg 14).toNat < (current.registers.reg 28).toNat ↔ _
      rw [first.output, first.outputBase, word]
      have zeroBase : addressAt call.place.output.base 0 = call.place.output.base := by
        simp [addressAt]
      have distance := distance_nat call.place.output.base (low := 0) (high := produced.size)
        (Nat.zero_le _) (by have := p.outputBound; have := entry.outputEnd; omega)
      rw [zeroBase, Nat.sub_zero] at distance
      rw [distance]
    by_cases offsetFits : offset ≤ produced.size
    · have allowed : ¬RangeCheck.copyOffset.refuses initial.registers := by rw [limitOffset]; omega
      have offsetPC : offsetChecked.registers.pc = addressAt call.place.code 256 := by
        rw [guardOffset.pc, ite_eq_right allowed]
        rfl
      have countOffset : offsetChecked.registers.reg 6 = BitVec.ofNat 64 length :=
        (guardOffset.stable 6 (by decide)).trans countWord
      obtain ⟨outputChecked, outputTrace, guardOutput⟩ := replay_range .copyOutput entry offsetPosition.machine offsetPC
      have outPosition := offsetPosition.after_range guardOutput
      have limitOutput : RangeCheck.copyOutput.refuses offsetChecked.registers ↔
          call.place.output.size < produced.size + length := by
        change (offsetChecked.registers.reg 15 - offsetChecked.registers.reg 16).toNat <
          (offsetChecked.registers.reg 6).toNat ↔ _
        rw [offsetPosition.outputEnd, offsetPosition.output,
          distance_nat _ p.outputBound (by have := entry.outputEnd; omega), countOffset,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt lengthBound]
        have := p.outputBound
        omega
      let checked := ([observed current.registers (exactSite 244)] ++ offsetTrace) ++ outputTrace
      have checkedPath : ScopedPath call.place checked current.machine outputChecked.machine :=
        (branch.1.append guardOffset.replay).append guardOutput.replay
      have checkedSize : checked.length = 5 := by
        simp [checked, guardOffset.length, guardOutput.length]
      by_cases outputFits : produced.size + length ≤ call.place.output.size
      · have good := And.intro (Nat.pos_of_ne_zero absent) (And.intro offsetFits outputFits)
        have allowedOutput : ¬RangeCheck.copyOutput.refuses offsetChecked.registers := by rw [limitOutput]; omega
        have pc264 : outputChecked.registers.pc = addressAt call.place.code 264 := by
          rw [guardOutput.pc, ite_eq_right allowedOutput]
          rfl
        have offsetFinal : outputChecked.registers.reg 28 = BitVec.ofNat 64 offset :=
          (guardOutput.stable 28 (by decide)).trans ((guardOffset.stable 28 (by decide)).trans offsetWord)
        have countFinal : outputChecked.registers.reg 6 = BitVec.ofNat 64 length :=
          (guardOutput.stable 6 (by decide)).trans countOffset
        obtain ⟨ready, working, pc268, source, lengthReady⟩ :=
          replay_match_source entry outPosition pc264 offsetFinal offsetFits
        obtain ⟨result, next, tail, ref, size, tailSchedule, done, output⟩ :=
          replay_match entry working pc268 (lengthReady.trans countFinal) source good.1 offsetFits outputFits
        refine ⟨next, (checked ++ _) ++ tail, ?_, (checkedPath.append ready).append done, ?_⟩
        · rw [matchSchedule, ite_eq_left good.1, ite_eq_left offsetFits, ite_eq_left outputFits]
          unfold checked
          rw [beginEvent, guardOffset.schedule, guardOutput.schedule, scheduled_at (data := []) pc264 rfl, tailSchedule]
          simp only [List.append_assoc]

        rw [ite_eq_left good]
        exact ⟨by simp only [List.length_append, checkedSize, size, List.length_cons, List.length_nil]; omega,
          result, ref, output⟩
      · have refused : RangeCheck.copyOutput.refuses offsetChecked.registers := by rw [limitOutput]; omega
        have rejectPC : outputChecked.registers.pc = addressAt call.place.code 298 := by
          rw [guardOutput.pc, ite_eq_left refused]
          rfl
        refine ⟨outputChecked, checked, ?_, checkedPath, ?_⟩
        · rw [matchSchedule, ite_eq_left (Nat.pos_of_ne_zero absent), ite_eq_left offsetFits, ite_eq_right outputFits,
            List.append_nil]
          unfold checked
          rw [beginEvent, guardOffset.schedule, guardOutput.schedule, List.append_assoc]

        rw [ite_eq_right (fun yes => outputFits yes.2.2)]
        exact ⟨Nat.le_of_eq checkedSize, rejectPC, outPosition.machine, outPosition.abi⟩
    · have denied : RangeCheck.copyOffset.refuses initial.registers := by rw [limitOffset]; omega
      have rejectPC : offsetChecked.registers.pc = addressAt call.place.code 298 := by
        rw [guardOffset.pc, ite_eq_left denied]
        rfl
      refine ⟨offsetChecked, _, ?_, branch.1.append guardOffset.replay, ?_⟩
      · rw [matchSchedule, ite_eq_left (Nat.pos_of_ne_zero absent), ite_eq_right offsetFits,
          List.append_nil, beginEvent, guardOffset.schedule]

      rw [ite_eq_right (fun yes => offsetFits yes.2.1)]
      exact ⟨by simp [guardOffset.length], rejectPC, offsetPosition.machine, offsetPosition.abi⟩

end Snappy.UncompressBlock.RISCV64
