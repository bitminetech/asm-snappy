import SnappyProofs.UncompressBlock.RISCV64OwnershipHeaders
import SnappyProofs.UncompressBlock.RISCV64Body

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock (observeHeader observeLiteral)
open EthLib.Networking.Snappy

private theorem singleton_owned (p : Placement) (past : List Event) (off : Nat) :
    OwnsEvents (BorrowedByte p) past [scheduled p.code off] :=
  ⟨acquire_none _ _ _ _, trivial⟩

private theorem literal_body_owned {call : Invocation} (entry : Entry call) (past : List Event)
    (consumed produced length : Nat) (earlier : PrefixCovered call.place.output.base past produced) :
    let trace := literalSchedule call.place consumed produced length
    OwnsEvents (BorrowedByte call.place) past trace ∧
    (consumed + length ≤ call.place.source.size → produced + length ≤ call.place.output.size →
      PrefixCovered call.place.output.base (past ++ trace) (produced + length)) := by
  unfold literalSchedule
  let enter := rangeSchedule call.place.code .literalInput
  split
  next available =>
    let check := rangeSchedule call.place.code .literalOutput
    split
    next fits =>
      have init := earlier.extend (later := enter) |>.extend (later := check)
      have found := literal_transfer_owned call.place ((past ++ enter) ++ check) consumed produced length
        (fun _ small => source_byte entry (by omega)) init
      have shape := (((range_owned call.place past .literalInput).append
        ((range_owned call.place _ .literalOutput).append
          (found.1.append (singleton_owned call.place _ 124)))))
      refine ⟨shape, fun _ _ => ?_⟩
      simpa only [List.append_assoc] using found.2.extend (later := [scheduled call.place.code 124])
    next no =>
      exact ⟨(range_owned call.place _ .literalInput).append
        ((range_owned call.place _ .literalOutput).append trivial), fun _ fits => False.elim (no fits)⟩
  next no =>
    exact ⟨(range_owned call.place _ .literalInput).append trivial, fun fits _ => False.elim (no fits)⟩

private theorem match_owned (p : Placement) (past : List Event) (produced length offset : Nat)
    (earlier : PrefixCovered p.output.base past produced) :
    let trace := matchSchedule p produced length offset
    OwnsEvents (BorrowedByte p) past trace ∧
    (0 < offset → offset ≤ produced → produced + length ≤ p.output.size →
      PrefixCovered p.output.base (past ++ trace) (produced + length)) := by
  unfold matchSchedule
  let head := [scheduled p.code 244]
  split
  next positive =>
    let check := rangeSchedule p.code .copyOffset
    split
    next behind =>
      let bounds := rangeSchedule p.code .copyOutput
      split
      next fits =>
        let enter := [scheduled p.code 264]
        have init := ((earlier.extend (later := head)).extend (later := check)).extend (later := bounds) |>.extend (later := enter)
        have result := copy_transfer_owned p ((((past ++ head) ++ check) ++ bounds) ++ enter)
          (produced - offset) produced length (by omega) init
        refine ⟨(singleton_owned p _ 244).append ((range_owned p _ .copyOffset).append
          ((range_owned p _ .copyOutput).append ((singleton_owned p _ 264).append
            (result.1.append (singleton_owned p _ 288))))), fun _ _ _ => ?_⟩
        simpa only [List.append_assoc] using result.2.extend (later := [scheduled p.code 288])
      next outOfRange =>
        exact ⟨(singleton_owned p _ 244).append ((range_owned p _ .copyOffset).append
          ((range_owned p _ .copyOutput).append trivial)), fun _ _ within => False.elim (outOfRange within)⟩
    next far =>
      exact ⟨(singleton_owned p _ 244).append ((range_owned p _ .copyOffset).append trivial),
        fun _ near _ => False.elim (far near)⟩
  next no =>
    exact ⟨(singleton_owned p _ 244).append trivial, fun yes _ _ => False.elim (no yes)⟩

set_option maxHeartbeats 3000000 in
private theorem header_owned {call : Invocation} (entry : Entry call) (past : List Event) (consumed produced : Nat)
    (tag : UInt8) (rest : List UInt8) (available : consumed < call.place.source.size)
    (size : rest.length = call.place.source.size - (consumed + 1))
    (earlier : PrefixCovered call.place.output.base past produced) :
    let head := headerControl call.place.output.size produced tag rest
    let trace := headerSchedule call.place consumed produced head
    OwnsEvents (BorrowedByte call.place) past trace ∧
    ∀ advance final, head.next = some (advance, final) →
      PrefixCovered call.place.output.base (past ++ trace) final := by
  let p := call.place
  let before := tagSchedule p consumed
  let current := past ++ before
  have first := tag_owned entry past available
  let input := consumed + 1
  have inputFits : input ≤ p.source.size := by dsimp only [input, p]; omega
  have sourceFit (width : Nat) : width ≤ rest.length ↔ input + width ≤ p.source.size := by rw [size]; dsimp only [input, p]; omega
  have setup := earlier.extend (later := before)
  by_cases literal : tag.toNat % 4 = 0
  · have structureEq : headerSchedule p consumed produced (headerControl p.output.size produced tag rest) =
        before ++ literalControlSchedule p input produced tag
          (if tag.toNat / 4 - 59 ≤ rest.length then fieldValue rest (tag.toNat / 4 - 59) else 0) := by
      simp only [headerSchedule, headerControl, literal, ite_true]
      rfl
    dsimp only
    rw [structureEq]
    let top := [scheduled p.code 32, scheduled p.code 36, scheduled p.code 40]
    have topOwned : OwnsEvents (BorrowedByte p) current top :=
      ⟨acquire_none _ _ _ _, acquire_none _ _ _ _, acquire_none _ _ _ _, trivial⟩
    unfold literalControlSchedule
    by_cases short : tag.toNat / 4 < 60
    · rw [ite_eq_left short]
      let length := tag.toNat / 4 + 1
      let shortTrace := [scheduled p.code 44, scheduled p.code 46]
      have shortOwned : OwnsEvents (BorrowedByte p) (current ++ top) shortTrace :=
        ⟨acquire_none _ _ _ _, acquire_none _ _ _ _, trivial⟩
      have body := literal_body_owned entry ((current ++ top) ++ shortTrace) input produced length
        (setup.extend (later := top) |>.extend (later := shortTrace))
      refine ⟨first.append (topOwned.append (shortOwned.append body.1)), ?_⟩
      intro advance final next
      simp only [headerControl, observeHeader, literal, short, ite_true] at next
      unfold observeLiteral at next
      split at next
      next yes =>
        obtain ⟨_, rfl⟩ := Option.some.inj next
        simpa only [current, List.append_assoc] using body.2 ((sourceFit length).mp yes.1) yes.2
      next _ => contradiction
    · rw [ite_eq_right short]
      dsimp only
      let width := tag.toNat / 4 - 59
      let fields := wideLengthSchedule p input width
      have fieldsOwned := wide_owned entry (current ++ top) input width
      by_cases enough : input + width ≤ p.source.size
      · have includeField := (sourceFit width).mpr enough
        have field : (if tag.toNat / 4 - 59 ≤ rest.length then fieldValue rest (tag.toNat / 4 - 59) else 0) =
            fieldValue rest width := ite_eq_left includeField
        rw [ite_eq_left enough, field]
        let length := fieldValue rest width + 1
        have body := literal_body_owned entry ((current ++ top) ++ fields) (input + width) produced length
          (setup.extend (later := top) |>.extend (later := fields))
        refine ⟨first.append (topOwned.append (fieldsOwned.append body.1)), ?_⟩
        intro advance final next
        simp only [headerControl, observeHeader, literal, short, ite_true, ite_false,
          show tag.toNat / 4 - 59 ≤ rest.length from includeField] at next
        unfold observeLiteral at next
        split at next
        next accepted =>
          obtain ⟨_, rfl⟩ := Option.some.inj next
          have enoughBytes : fieldValue rest width + 1 ≤ (rest.drop width).length := accepted.1
          rw [List.length_drop, size] at enoughBytes
          have sourceRoom : input + width + length ≤ p.source.size := by
            dsimp only [input, length, p] at enoughBytes enough ⊢
            omega
          simpa only [current, List.append_assoc] using body.2 sourceRoom accepted.2
        next _ => contradiction
      · have excludeField : ¬width ≤ rest.length := fun h => enough ((sourceFit width).mp h)
        rw [ite_eq_right enough]
        refine ⟨first.append (topOwned.append (fieldsOwned.append trivial)), ?_⟩
        intro advance final next
        simp only [headerControl, observeHeader, literal, short, ite_true, ite_false,
          show ¬tag.toNat / 4 - 59 ≤ rest.length from excludeField] at next
        contradiction
  · have structureEq : headerSchedule p consumed produced (headerControl p.output.size produced tag rest) =
        before ++ copyControlSchedule p input produced tag
          (if copyWidth tag.toNat ≤ rest.length then fieldValue rest (copyWidth tag.toNat) else 0) := by
      simp only [headerSchedule, headerControl, literal, ite_false]
      rfl
    dsimp only
    rw [structureEq]
    unfold copyControlSchedule
    let width := copyWidth tag.toNat
    let fields := copyHeaderSchedule p input tag
    have fieldsOwned := copy_header_owned entry current input tag
    by_cases enough : input + width ≤ p.source.size
    · have includeField := (sourceFit width).mpr enough
      rw [ite_eq_left enough, ite_eq_left includeField]
      let offset := copyTagHigh tag.toNat + fieldValue rest width
      let length := copyTagLen tag.toNat
      have body := match_owned p (current ++ fields) produced length offset (setup.extend (later := fields))
      refine ⟨first.append (fieldsOwned.append body.1), ?_⟩
      intro advance final next
      simp only [headerControl, observeHeader, literal, ite_false,
        show copyWidth tag.toNat ≤ rest.length from includeField, ite_true] at next
      split at next
      next accepted =>
        obtain ⟨_, rfl⟩ := Option.some.inj next
        simpa only [current, List.append_assoc] using body.2 accepted.1 accepted.2.1 accepted.2.2
      next _ => contradiction
    · have excludeField : ¬width ≤ rest.length := fun h => enough ((sourceFit width).mp h)
      rw [ite_eq_right enough]
      refine ⟨first.append (fieldsOwned.append trivial), ?_⟩
      intro advance final next
      simp only [headerControl, observeHeader, literal, ite_false,
        show ¬copyWidth tag.toNat ≤ rest.length from excludeField] at next
      contradiction

set_option maxHeartbeats 3000000 in
theorem suffix_owned {call : Invocation} (entry : Entry call) (fuel : Nat)
    (past : List Event) (consumed produced : Nat)
    (initialized : PrefixCovered call.place.output.base past produced) :
    OwnsEvents (BorrowedByte call.place) past
      (scheduleSteps call.place consumed produced (suffixTape call consumed produced fuel)) := by
  induction fuel generalizing past consumed produced with
  | zero =>
    unfold suffixTape
    cases call.place.input.drop consumed <;>
      exact ⟨acquire_none _ _ _ _, acquire_none _ _ _ _, status_owned call.place _ _⟩
  | succ fuel ih =>
    cases remaining : call.place.input.drop consumed with
    | nil =>
      simp only [suffixTape, remaining, controlTape, scheduleSteps, endSchedule]
      exact ⟨acquire_none _ _ _ _, acquire_none _ _ _ _, (status_owned call.place _ _)⟩
    | cons tag rest =>
      have length : rest.length + 1 = call.place.source.size - consumed := by
        have h := congrArg List.length remaining
        rw [List.length_drop, entry.inputSize, List.length_cons] at h
        omega
      have available : consumed < call.place.source.size := by omega
      have restLength : rest.length = call.place.source.size - (consumed + 1) := by omega
      let head := headerControl call.place.output.size produced tag rest
      let trace := headerSchedule call.place consumed produced head
      have checked := header_owned entry past consumed produced tag rest available restLength initialized
      have observed : head = headerControl call.place.output.size produced tag rest := rfl
      cases action : head.next with
      | none =>
        simp only [suffixTape, remaining, controlTape, scheduleSteps, ← observed, action]
        exact checked.1.append (status_owned call.place _ false)
      | some pair =>
        obtain ⟨advance, size⟩ := pair
        have tail : rest.drop advance = call.place.input.drop (consumed + 1 + advance) := by
          rw [← List.drop_drop, ← List.drop_drop, remaining]
          rfl
        simp only [suffixTape, remaining, controlTape, scheduleSteps, ← observed, action, tail]
        exact checked.1.append (ih (past ++ trace) (consumed + 1 + advance) size (checked.2 advance size action))

theorem public_schedule_owned {call : Invocation} (entry : Entry call) :
    OwnsEvents (BorrowedByte call.place) [] (publicSchedule call.place) := by
  unfold publicSchedule
  refine (prologue_owned entry []).append ?_
  have owned := suffix_owned entry call.place.source.size ([] ++ prologueSchedule call.place) 0 0
    (fun _ impossible => False.elim (Nat.not_lt_zero _ impossible))
  unfold suffixTape at owned
  rw [List.drop_zero] at owned
  exact owned

set_option maxHeartbeats 4000000 in
theorem suffix_covered {call : Invocation} (entry : Entry call) (fuel : Nat)
    (past : List Event) (consumed : Nat) (produced bytes : ByteArray)
    (initialized : PrefixCovered call.place.output.base past produced.size)
    (success : suffixResult call consumed produced fuel = some bytes) :
    PrefixCovered call.place.output.base
      (past ++ scheduleSteps call.place consumed produced.size (suffixTape call consumed produced.size fuel))
      bytes.size := by
  induction fuel generalizing past consumed produced with
  | zero =>
    cases remainder : call.place.input.drop consumed with
    | nil =>
      have eq : produced = bytes := by
        unfold suffixResult at success
        rw [remainder] at success
        simp only [decompressElements, Except.toOption, finishDecode, Option.filter_some] at success
        split at success
        · exact Option.some.inj success
        · contradiction
      exact eq ▸ initialized.extend
    | cons tag rest => simp [suffixResult, remainder, decompressElements, finishDecode, Except.toOption] at success
  | succ fuel ih =>
    cases remainder : call.place.input.drop consumed with
    | nil =>
      have size : produced = bytes := by
        unfold suffixResult at success
        rw [remainder] at success
        simp only [decompressElements, Except.toOption, finishDecode, Option.filter_some] at success
        split at success
        · exact Option.some.inj success
        · contradiction
      exact size ▸ initialized.extend
    | cons tag rest =>
      have length : rest.length + 1 = call.place.source.size - consumed := by
        have h := congrArg List.length remainder
        rw [List.length_drop, entry.inputSize, List.length_cons] at h
        omega
      have available : consumed < call.place.source.size := by omega
      have restLength : rest.length = call.place.source.size - (consumed + 1) := by omega
      let head := headerControl call.place.output.size produced.size tag rest
      have checked := header_owned entry past consumed produced.size tag rest available restLength initialized
      have observed := observeHeader_matches call.place.output.size produced tag rest
      change _ = head.next at observed
      have reduction := success
      unfold suffixResult at reduction
      rw [remainder, decompressElements_first] at reduction
      cases result : relativeElement call.place.output.size tag rest produced with
      | none =>
        rw [result] at reduction
        simp [finishDecode] at reduction
      | some accepted =>
        have action : head.next = some (accepted.1, accepted.2.size) := by
          rw [← observed, result]
          rfl
        have farther : suffixResult call (consumed + 1 + accepted.1) accepted.2 fuel = some bytes := by
          have suffix : call.place.input.drop (consumed + 1 + accepted.1) = rest.drop accepted.1 := by
            rw [← List.drop_drop, ← List.drop_drop, remainder]
            rfl
          unfold suffixResult
          rw [suffix]
          rw [result] at reduction
          exact reduction
        have tail : rest.drop accepted.1 = call.place.input.drop (consumed + 1 + accepted.1) := by
          rw [← List.drop_drop, ← List.drop_drop, remainder]
          rfl
        have known := ih (past ++ headerSchedule call.place consumed produced.size head)
          (consumed + 1 + accepted.1) accepted.2 (checked.2 _ _ action) farther
        simpa only [suffixTape, remainder, controlTape, scheduleSteps, ← show head =
          headerControl call.place.output.size produced.size tag rest from rfl, action, tail, List.append_assoc] using known

theorem public_schedule_covers_result {call : Invocation} (entry : Entry call) {bytes : ByteArray}
    (success : suffixResult call 0 ByteArray.empty call.place.source.size = some bytes) :
    PrefixCovered call.place.output.base (publicSchedule call.place) bytes.size := by
  have found := suffix_covered entry call.place.source.size (prologueSchedule call.place) 0 ByteArray.empty bytes
    (fun _ impossible => False.elim (Nat.not_lt_zero _ impossible)) success
  simpa only [publicSchedule, publicEncoding, suffixTape, List.drop_zero, ByteArray.size_empty] using found

end Snappy.UncompressBlock.RISCV64
