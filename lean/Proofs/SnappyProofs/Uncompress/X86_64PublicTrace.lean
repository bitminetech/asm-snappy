import SnappyProofs.Uncompress.X86_64Postcondition
import SnappyProofs.Uncompress.X86_64PublicDecoder
import SnappyProofs.Uncompress.ARM64PublicResult

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access CallState)

private theorem front_trace_public {left right : Invocation} (same : PublicEq left right) :
    frontTrace left = frontTrace right := by
  unfold frontTrace
  rw [same.code, same.frame]
  congr 1
  apply List.map_congr_left
  intro index _
  unfold prefixEvents
  rw [same.code]
  simp only [Placement.slot, same.frame]
  split <;> simp [same.header]

private theorem guards_public {left right : Invocation} (same : PublicEq left right) :
    guardRows left = guardRows right := by
  unfold guardRows
  rw [public_parse same, same.code, same.output, same.capacity]
  simp only [Placement.slot, same.frame]

private theorem end_public {left right : Invocation} (same : PublicEq left right) (status : SnappyReference.Refusal) :
    refusalTrace left status = refusalTrace right status := by
  unfold refusalTrace restoreTrace
  simp only [same.code, Placement.slot, same.frame]

private theorem prep_public {left right : Invocation} (same : PublicEq left right) :
    preparationRows left = preparationRows right := by
  unfold preparationRows
  simp only [same.code, Placement.slot, same.frame]

private theorem front_public {left right : Invocation} {lf rf : CallState} {lc rc : Nat} {lt rt lg rg}
    {la ra : Cpu} (verified : CalleeProofs) (a : Entry left) (b : Entry right) (same : PublicEq left right)
    (lread : ReadTransition left lf lc lt) (rread : ReadTransition right rf rc rt)
    (lguard : GuardRun left lf la lg) (rguard : GuardRun right rf ra rg) :
    frontTrace left ++ lt ++ lg = frontTrace right ++ rt ++ rg := by
  obtain ⟨_, leaf⟩ := verified.reader.publicTrace (entryForReader a) (entryForReader b) (public_reader_contract a b same)
    lread.live rread.live
  rw [front_trace_public same, leaf, guard_trace_shape a lread lguard, guard_trace_shape b rread rguard, guards_public same]

private theorem block_public_success {left right : Invocation} {n used : Nat} (same : PublicEq left right)
    (lp : SnappyReference.readLength left.place.bytes = some (n, used))
    (rp : SnappyReference.readLength right.place.bytes = some (n, used))
    (leftCapacity : 24 + n ≤ left.place.capacity) (rightCapacity : 24 + n ≤ right.place.capacity) :
    (SnappyReference.uncompressBlock (left.place.bytes.drop used) n).toOption.isSome =
      (SnappyReference.uncompressBlock (right.place.bytes.drop used) n).toOption.isSome := by
  have shape := same.control
  unfold metadata at shape
  simp only [lp, rp, ite_eq_right (Nat.not_lt.mpr leftCapacity), ite_eq_right (Nat.not_lt.mpr rightCapacity)] at shape
  exact Snappy.Uncompress.ARM64.block_success_public (by rw [List.length_drop, List.length_drop, same.length]) shape

private theorem decoder_public_return {s : Invocation} {r : CallState} {cpu : Cpu} {n used count : Nat}
    {finish : Snappy.UncompressBlock.X86_64.CallState} {trace}
    (entry : Entry s) (ready : GuardReady s r cpu n used)
    (layout : DecoderLayout s cpu n used)
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart s) r)
    (run : DecodeTransition (decoderState s (decoderPreparation cpu)) finish count trace) :
    decide (finish.cpu.regs.rax = 0#64) =
      (SnappyReference.uncompressBlock (s.place.bytes.drop used) n).toOption.isSome := by
  have result := run.reference
  change Snappy.UncompressBlock.X86_64.Corresponds (decoderPreparation cpu) finish.cpu
    (Snappy.UncompressBlock.X86_64.reference (decoderPreparation cpu)) at result
  rw [reference_for_decoder entry ready layout reference] at result
  cases answer : SnappyReference.uncompressBlock (s.place.bytes.drop used) n with
  | error failure =>
    rw [answer] at result
    have status : finish.cpu.regs.rax = 2#64 := result
    rw [status]
    rfl
  | ok payload =>
    rw [answer] at result
    change finish.cpu.regs.rax = 0#64 ∧ _ at result
    rw [result.1]
    rfl

private theorem typed_block_entry {s : Invocation} {r : CallState} {cpu : Cpu}
    {readCount n used : Nat} {initial guarded}
    (entry : Entry s) (read : ReadTransition s r readCount initial) (guard : GuardRun s r cpu guarded)
    (parsed : SnappyReference.readLength s.place.bytes = some (n, used))
    (ready : GuardReady s r cpu n used) (layout : DecoderLayout s cpu n used) :
    Snappy.UncompressBlock.X86_64.CallEntry (decoderState s (decoderPreparation cpu)) := by
  have target : cpu.rip + 0xfffffffffffff8da#64 = decoderBase s.place.code := by
    rw [ready.pc, decoder_enter_address]
  have mapped : canonical (decoderBase s.place.code) = true := by
    simpa using entry.layout.decoderValid.2 0 (by change 0 < 385; decide)
  have frame := ((reader_machine_frame entry read).trans guard.frame).trans
    (preparation_machine_frame cpu ready.running _ target mapped)
  exact enter_decoder entry ready layout parsed read.reference (frame.2.2.2.2.2.1.trans entry.direction)

private theorem decoder_tail_public {left right : Invocation} {lf rf : Cpu} (same : PublicEq left right)
    (lp : lf.rip = left.place.code + 106#64) (rp : rf.rip = right.place.code + 106#64)
    (lrun : lf.ms = none) (rrun : rf.ms = none)
    (status : decide (lf.regs.rax = 0#64) = decide (rf.regs.rax = 0#64)) :
    decoderCheckTrace lf ++
      (if lf.regs.rax = 0#64 then publishTrace left.place.code (left.place.slot 8) left.place.output else []) ++
      restoreTrace left.place.code (left.place.slot 8) =
    decoderCheckTrace rf ++
      (if rf.regs.rax = 0#64 then publishTrace right.place.code (right.place.slot 8) right.place.output else []) ++
      restoreTrace right.place.code (right.place.slot 8) := by
  rw [decoder_check_shape lp lrun, decoder_check_shape rp rrun]
  have statusEq : (lf.regs.rax = 0#64) = (rf.regs.rax = 0#64) := by
    apply propext
    exact ⟨fun h => of_decide_eq_true (status ▸ decide_eq_true h),
      fun h => of_decide_eq_true (status.symm ▸ decide_eq_true h)⟩
  by_cases accepted : lf.regs.rax = 0#64
  · have other : rf.regs.rax = 0#64 := statusEq ▸ accepted
    simp only [accepted, other, ite_true, same.code, same.output, Placement.slot, same.frame]
  · have other : rf.regs.rax ≠ 0#64 := fun success => accepted (statusEq.symm ▸ success)
    simp only [accepted, other, ite_false, same.code, Placement.slot, same.frame]

set_option maxHeartbeats 4750000 in
theorem layout_public {left right : Invocation} {lt rt : List (List Access)}
    (verified : CalleeProofs) (a : Entry left) (b : Entry right) (same : PublicEq left right)
    (one : TraceLayout left lt) (two : TraceLayout right rt) : lt = rt := by
  have parse := public_parse same
  cases one with
  | malformed lread lguard lp =>
    rw [lp] at parse
    cases two with
    | malformed rread rguard rp =>
      rw [front_public verified a b same lread rread lguard rguard, end_public same]
    | inadequate _ _ rp _ => rw [rp] at parse; cases parse
    | decoded _ _ rp _ _ _ _ => rw [rp] at parse; cases parse
  | @inadequate _ _ _ n used _ _ lread lguard lp low =>
    rw [lp] at parse
    cases two with
    | malformed _ _ rp => rw [rp] at parse; cases parse
    | inadequate rread rguard rp _ =>
      rw [front_public verified a b same lread rread lguard rguard, end_public same]
    | decoded _ _ rp ready _ _ _ =>
      rw [rp] at parse
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj parse)
      have cap := ready.capacity
      rw [same.capacity] at low
      omega
  | @decoded _ la _ n used _ _ _ ld _ _ lread lguard lp lready llayout leftCall leftTail =>
    rw [lp] at parse
    cases two with
    | malformed _ _ rp => rw [rp] at parse; cases parse
    | inadequate _ _ rp low =>
      rw [rp] at parse
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj parse)
      have cap := lready.capacity
      rw [same.capacity] at cap
      omega
    | @decoded _ ra _ rn ru _ _ _ rd _ _ rread rguard rp rready rlayout rightCall rightTail =>
      rw [rp] at parse
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj parse)
      have view := public_decoder_call verified a b same lread rread lp rp lready rready llayout rlayout
      obtain ⟨_, blockTrace⟩ := verified.decoder.publicTrace
        (typed_block_entry a lread lguard lp lready llayout)
        (typed_block_entry b rread rguard rp rready rlayout)
        view leftCall.runs rightCall.runs
      have leftCode : ld.cpu.rip = left.place.code + 106#64 := leftCall.abi.2.1.trans llayout.link
      have rightCode : rd.cpu.rip = right.place.code + 106#64 := rightCall.abi.2.1.trans rlayout.link
      have matched := (decoder_public_return a lready llayout lread.reference leftCall).trans
        ((block_public_success same lp rp lready.capacity rready.capacity).trans
          (decoder_public_return b rready rlayout rread.reference rightCall).symm)
      rw [front_public verified a b same lread rread lguard rguard, blockTrace, leftTail, rightTail,
        prepare_trace_shape a lready lread.reference, prepare_trace_shape b rready rread.reference,
        prep_public same, decoder_tail_public same leftCode rightCode leftCall.abi.2.2.1 rightCall.abi.2.2.1 matched]

theorem completed_public_trace {left right lf rf : Invocation} {stepsL stepsR : Nat} {lt rt : List (List Access)}
    (verified : CalleeProofs) (a : Entry left) (b : Entry right) (same : PublicEq left right)
    (first : Runs left lf stepsL lt) (second : Runs right rf stepsR rt) :
    stepsL = stepsR ∧ lt = rt := by
  have rows := layout_public verified a b same (complete_trace verified a first) (complete_trace verified b second)
  exact ⟨first.2.2.1.symm.trans ((congrArg List.length rows).trans second.2.2.1), rows⟩

end Snappy.Uncompress.X86_64
