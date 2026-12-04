import SnappyProofs.UncompressBlock.ARM64LiteralElement
import SnappyProofs.UncompressBlock.ARM64CopyHeader

namespace Snappy.UncompressBlock.ARM64

open Arm64
open EthLib.Networking.Snappy

def streamTag (initial : State) (consumed : Nat) : BitVec 8 :=
  initial.mem.read8 (sourceBase initial + BitVec.ofNat 64 consumed)

def elementWords (initial : State) (consumed : Nat) : List Address :=
  let tag := streamTag initial consumed
  tag.zeroExtend 64 ::
    (if tag.toNat % 4 = 0 then
      if tag.toNat / 4 < 60 then [] else longHeaderWords initial (consumed + 1) (tag.toNat / 4 - 59)
    else
      copyHeaderWords initial (consumed + 1) (copyFieldBytes tag))

def literalAction (initial : State) (consumed : Nat) (produced : ByteArray)
    (length : Nat) : Option (Nat × ByteArray) :=
  if consumed + length ≤ sourceSize initial ∧ produced.size + length ≤ outputSize initial then
    some (consumed + length, produced ++ literalSlice initial consumed length)
  else
    none

def copyAction (initial : State) (consumed : Nat) (produced : ByteArray)
    (offset length : Nat) : Option (Nat × ByteArray) :=
  if 0 < offset ∧ offset ≤ produced.size ∧ produced.size + length ≤ outputSize initial then
    (copyBytes produced offset length).toOption.map (consumed, ·)
  else
    none

def elementAction (initial : State) (consumed : Nat) (produced : ByteArray) : Option (Nat × ByteArray) :=
  let tag := streamTag initial consumed
  let afterTag := consumed + 1
  if tag.toNat % 4 = 0 then
    if tag.toNat / 4 < 60 then
      literalAction initial afterTag produced (tag.toNat / 4 + 1)
    else
      let extra := tag.toNat / 4 - 59
      if afterTag + extra ≤ sourceSize initial then
        literalAction initial (afterTag + extra) produced (offsetField initial afterTag extra + 1)
      else
        none
  else
    let width := copyFieldBytes tag
    if afterTag + width ≤ sourceSize initial then
      let offset := copyTagOffsetHigh tag + offsetField initial afterTag width
      copyAction initial (afterTag + width) produced offset (copyTagLength tag)
    else
      none

def ElementResult (initial final : State) (consumed : Nat) (action : Option (Nat × ByteArray)) : Prop :=
  match action with
  | none => CorruptResult initial final
  | some (next, output) =>
    consumed < next ∧ LoopEntry initial final next output ∧ PermissionsUnchanged initial final

private theorem literalAction_result {initial final : State} {first consumed length : Nat}
    {produced : ByteArray} (progress : first < consumed)
    (post : LiteralResult initial final consumed produced length) :
    ElementResult initial final first (literalAction initial consumed produced length) := by
  by_cases fits : consumed + length ≤ sourceSize initial ∧ produced.size + length ≤ outputSize initial
  · rw [LiteralResult, ite_eq_left fits] at post
    simpa only [literalAction, ElementResult, ite_eq_left fits] using
      And.intro (show first < consumed + length by omega) post
  · rw [LiteralResult, ite_eq_right fits] at post
    simpa only [literalAction, ite_eq_right fits, ElementResult] using post

private theorem copyAction_result {initial final : State} {first consumed offset length : Nat}
    {produced : ByteArray} (progress : first < consumed)
    (post : CopyResult initial final consumed produced offset length) :
    ElementResult initial final first (copyAction initial consumed produced offset length) := by
  by_cases fits : 0 < offset ∧ offset ≤ produced.size ∧ produced.size + length ≤ outputSize initial
  · rw [CopyResult, ite_eq_left fits] at post
    obtain ⟨decoded, copy, loop, permissions⟩ := post
    simpa only [copyAction, ite_eq_left fits, copy, Except.toOption, Option.map_some, ElementResult] using
      And.intro progress (And.intro loop permissions)
  · rw [CopyResult, ite_eq_right fits] at post
    simpa only [copyAction, ite_eq_right fits, ElementResult] using post

/-- Run one complete Snappy element or return corruption, using only genuine
instructions from the loaded decoder image. -/
theorem replay_element {initial current : State} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (loop : LoopEntry initial current consumed produced)
    (permissions : PermissionsUnchanged initial current) (available : consumed < sourceSize initial) :
    ∃ final steps trace, MetadataRun initial.pc steps trace (elementWords initial consumed) current final ∧
      steps ≤ 6 * outputSize initial + 500 ∧
      ElementResult initial final consumed (elementAction initial consumed produced) := by
  obtain ⟨header, tagTrace, dispatch, position, atHeader, tagWord, kind⟩ :=
    replay_element_start entry loop permissions available
  let tag := streamTag initial consumed
  change MetadataRun initial.pc 5 tagTrace [tag.zeroExtend 64] current header at dispatch
  change header.regs.regs 7#5 = tag.zeroExtend 64 at tagWord
  change (header.regs.regs 8#5).toNat = tag.toNat % 4 at kind
  change header.pc = initial.pc + (if tag.toNat % 4 = 0 then 40#64 else 184#64) at atHeader
  by_cases literal : tag.toNat % 4 = 0
  · rw [ite_eq_left literal] at atHeader
    by_cases short : tag.toNat / 4 < 60
    · obtain ⟨final, steps, trace, ran, bound, post⟩ :=
        replay_short_literal_element entry position atHeader tagWord short
      have result := literalAction_result (Nat.lt_succ_self consumed) post
      refine ⟨final, 5 + steps, tagTrace ++ trace, ?_, by omega, ?_⟩
      · have path := dispatch.append ran
        simpa only [elementWords, show streamTag initial consumed = tag from rfl,
          ite_eq_left literal, ite_eq_left short, List.singleton_append, List.append_nil] using path
      · unfold elementAction
        rw [show streamTag initial consumed = tag from rfl, ite_eq_left literal, ite_eq_left short]
        exact result
    · have long : 60 ≤ tag.toNat / 4 := by omega
      obtain ⟨final, steps, trace, ran, bound, post⟩ :=
        replay_long_literal_element entry position atHeader tagWord long
      let width := tag.toNat / 4 - 59
      change LongLiteralResult initial final (consumed + 1) produced width at post
      refine ⟨final, 5 + steps, tagTrace ++ trace, ?_, by omega, ?_⟩
      · have path := dispatch.append ran
        simpa only [elementWords, show streamTag initial consumed = tag from rfl,
          ite_eq_left literal, ite_eq_right short, List.singleton_append] using path
      · unfold elementAction
        rw [show streamTag initial consumed = tag from rfl, ite_eq_left literal, ite_eq_right short]
        by_cases fits : consumed + 1 + width ≤ sourceSize initial
        · rw [LongLiteralResult, ite_eq_left fits] at post
          rw [ite_eq_left fits]
          exact literalAction_result (by omega) post
        · rw [LongLiteralResult, ite_eq_right fits] at post
          rw [ite_eq_right fits]
          exact post
  · rw [ite_eq_right literal] at atHeader
    obtain ⟨final, steps, trace, ran, bound, post⟩ :=
      replay_copy_element entry position atHeader tagWord kind
    change steps ≤ 6 * copyTagLength tag + 24 at bound
    change CopyHeaderResult initial final (consumed + 1) produced (copyFieldBytes tag)
      (copyTagOffsetHigh tag) (copyTagLength tag) at post
    have length : copyTagLength tag ≤ 64 := by
      have := tag.isLt
      unfold copyTagLength
      split <;> omega
    refine ⟨final, 5 + steps, tagTrace ++ trace, ?_, by omega, ?_⟩
    · have path := dispatch.append ran
      simpa only [elementWords, show streamTag initial consumed = tag from rfl,
        ite_eq_right literal, List.singleton_append] using path
    · unfold elementAction
      rw [show streamTag initial consumed = tag from rfl, ite_eq_right literal]
      by_cases fits : consumed + 1 + copyFieldBytes tag ≤ sourceSize initial
      · rw [CopyHeaderResult, ite_eq_left fits] at post
        rw [ite_eq_left fits]
        exact copyAction_result (by omega) post
      · rw [CopyHeaderResult, ite_eq_right fits] at post
        rw [ite_eq_right fits]
        exact post

end Snappy.UncompressBlock.ARM64
