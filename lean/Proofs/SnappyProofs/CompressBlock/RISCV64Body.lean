import SnappyProofs.CompressBlock.RISCV64BodyPlan
import SnappyProofs.CompressBlock.RISCV64BodyDispatch
import SnappyProofs.CompressBlock.RISCV64MatchRound
import SnappyProofs.CompressBlock.RISCV64Suffix

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (Covers OwnsEvents)
open EthLib.Networking.Snappy

set_option maxRecDepth 65536
set_option maxHeartbeats 25000000

def BodyKeeps (r : Reg) : Prop := SearchKeeps r ∧ RoundKeeps r ∧ ResumeKeeps r ∧ SuffixKeeps r

def bodySteps (n pending : Nat) : Nat := 30 + (160 + 90 * n) * (n - pending)

structure BodyCompleted (start : Call) (before after : Cursor start) (emitted encoded : ByteArray)
    (level pending : Nat) (mode : BodyMode) (past trace : List Event) : Prop where
  ran : Path image start.code trace before.machine after.machine
  cost : trace.length ≤ bodySteps start.input.length pending
  pc : after.cpu.pc = start.code + 1024#64
  cursor : after.cpu.reg 21 = start.target + BitVec.ofNat 64 encoded.size
  keeps : ∀ r, BodyKeeps r → after.cpu.reg r = before.cpu.reg r
  readback : PrefixReadback start after.memory encoded
  outside : ∀ a, ¬start.scratchRegion.contains a 1 →
    (∀ i < encoded.size, a ≠ start.target + BitVec.ofNat 64 i) →
    after.memory.cells a = before.memory.cells a
  correct : SnappyReference.blockElementsEncoding start.input.toByteArray encoded
  tight : encoded.size ≤ start.input.length + start.input.length / 15 + 1
  grows : emitted.size ≤ encoded.size
  owns : OwnsEvents (fun a => Borrowed start a 1) past trace
  plan : BodyPlan start level pending emitted mode before.memory encoded trace

private theorem literal_grows {start : Call} (emitted : ByteArray) {lo hi : Nat}
    (fits : hi ≤ start.input.length) :
    emitted.size ≤ (emitLiteral emitted start.input.toByteArray lo hi).size := by
  by_cases positive : lo < hi
  · rw [emitLiteralSize (start := start) emitted positive fits]
    omega
  · rw [emitLiteral, ite_eq_right positive]
    exact Nat.le_refl _

private theorem copied_grows {start : Call} (emitted : ByteArray) {lo hi candidate length : Nat}
    (fits : hi ≤ start.input.length) :
    emitted.size ≤ (roundEncoded start emitted lo hi candidate length).size := by
  rw [roundEncoded, emitCopiesSize]
  exact Nat.le_trans (literal_grows emitted fits) (Nat.le_add_right _ _)

private theorem fixedAfter {start : Call} {n a : Cursor start} {level : Nat} (fixed : SearchFixed start n level)
    (keeps : ∀ r, RoundKeeps r → a.cpu.reg r = n.cpu.reg r) : SearchFixed start a level :=
  ⟨(keeps 9 (by unfold RoundKeeps; decide)).trans fixed.source,
   (keeps 19 (by unfold RoundKeeps; decide)).trans fixed.table,
   (keeps 22 (by unfold RoundKeeps; decide)).trans fixed.shift,
   (keeps 23 (by unfold RoundKeeps; decide)).trans fixed.guard,
   (keeps 27 (by unfold RoundKeeps; decide)).trans fixed.multiplier⟩

/-- Iterate actual search, literal, copy and refresh retirements until
the suffix completes the EthLib block encoding. The proof decreases
the remaining input beyond the certified prefix at every match. -/
theorem writeBody {start : Call} (entry : Entry image start) (initial : Cursor start)
    {level : Nat} {mode : BodyMode} (valid : level ≤ 6) (large : 17 ≤ start.input.length)
    (pending : Nat) (emitted : ByteArray) (context : BodyContext start initial level pending emitted)
    (pc : BodyAt start initial level pending mode) (past : List Event)
    (initialized : ∀ i < 2 * tableCapacity level, Covers past (start.scratch + BitVec.ofNat 64 i)) :
    ∃ after : Cursor start, ∃ encoded trace, BodyCompleted start initial after emitted encoded level pending mode past trace := by
  generalize measure : start.input.length - pending = fuel
  induction fuel using Nat.strongRecOn generalizing initial pending emitted mode past with
  | _ fuel ih =>
    obtain ⟨a, firstTrace, dispatched⟩ := dispatchBody entry initial valid large context pc past initialized
    obtain ⟨outcome, dispatchPlan, target⟩ := dispatched.planned
    cases outcome with
    | none =>
      have suffix := target
      let encoded := suffixEncoded start emitted pending
      obtain ⟨after, finished⟩ := writeSuffix entry a emitted pending suffix dispatched.context.sourceLength
        dispatched.context.pendingReg dispatched.context.fixed.source dispatched.context.output dispatched.context.cert
        dispatched.context.readback
      refine ⟨after, encoded, firstTrace ++ suffixTrace start pending emitted.size,
        ⟨Path.append dispatched.ran finished.ran, ?_, finished.pc, finished.cursor, ?_, finished.writes.bytesAt,
          ?_, finished.correct, finished.tight, literal_grows emitted (Nat.le_refl _),
          dispatched.owns.append (finished.owns _), .suffix dispatchPlan⟩⟩
      · rw [List.length_append, bodySteps]
        have searchTime := dispatched.cost
        have finishTime := finished.cost
        have weight : 52 ≤ 160 + 90 * start.input.length := by omega
        have enough := Nat.mul_le_mul_right (start.input.length - pending) weight
        omega
      · intro r keep
        exact (finished.keeps r keep.2.2.2).trans (dispatched.keeps r keep.1)
      · intro address outsideScratch outsideTarget
        have endOnly := finished.writes.outside address (fun i hi => outsideTarget i (by rwa [byteArrayListLength] at hi))
        exact endOnly.trans (dispatched.outside address outsideScratch)
    | some pair =>
      obtain ⟨pos, candidate⟩ := pair
      have prepared := target
      obtain ⟨b, length, roundTrace, round⟩ := writeMatchRound entry a valid dispatched.context prepared
      let ending := pos + length
      let newOutput := roundEncoded start emitted pending pos candidate length
      have progress : pending < ending := by
        have min := round.minLength
        have order := prepared.ordered
        omega
      have limit := round.fits
      have bLength := (round.kept 18 (by unfold RoundKeeps; decide)).trans dispatched.context.sourceLength
      let beforeResume := firstTrace ++ roundTrace
      have owns : OwnsEvents (fun a => Borrowed start a 1) past beforeResume :=
        dispatched.owns.append (round.owns _)
      have ran : Path image start.code beforeResume initial.machine b.machine :=
        Path.append dispatched.ran round.ran
      obtain ⟨c, resumeTrace, resumed⟩ := resumeAfterCopy entry b level (pos + 1) ending valid (by omega)
        (by have min := round.minLength; omega) limit round.pc round.endReg
        (fixedAfter dispatched.context.fixed round.kept) round.table
        (past ++ beforeResume) (fun i hi => (initialized i hi).extend)
      let beforeNext := beforeResume ++ resumeTrace
      have ownsFirst : OwnsEvents (fun a => Borrowed start a 1) past beforeNext := owns.append resumed.owns
      have executed : Path image start.code beforeNext initial.machine c.machine := Path.append ran resumed.ran
      have ready : BodyContext start c level ending newOutput :=
        ⟨resumed.fixed, (resumed.kept 18 (by unfold ResumeKeeps; decide)).trans bLength, resumed.pending,
          (resumed.kept 21 (by unfold ResumeKeeps; decide)).trans round.output, round.certificate,
          PrefixReadback.keepScratch entry round.writes.bytesAt (outputRoom round.certificate) resumed.outside⟩
      have decrease : start.input.length - ending < fuel := by omega
      obtain ⟨after, encoded, restTrace, rest⟩ := ih _ decrease c ending newOutput ready resumed.bodyAt
        (past ++ beforeNext) (fun i hi => (initialized i hi).extend) rfl
      have currentFits : pos ≤ start.input.length := by have posWithin := prepared.inside; omega
      refine ⟨after, encoded, beforeNext ++ restTrace, ⟨Path.append executed rest.ran, ?_, rest.pc, rest.cursor,
        ?_, rest.readback, ?_, rest.correct, rest.tight, Nat.le_trans (copied_grows (lo := pending) (candidate := candidate) (length := length) emitted currentFits) rest.grows,
        ownsFirst.append rest.owns, ?_⟩⟩
      · rw [List.length_append, bodySteps]
        have searchTime := dispatched.cost
        have roundTime := round.cost
        have resumeTime := resumed.cost
        have restTime := rest.cost
        have prefixTime : beforeNext.length ≤ 160 + 90 * start.input.length := by
          simp only [beforeNext, beforeResume, List.length_append]
          omega
        have credit : start.input.length - ending + 1 ≤ start.input.length - pending := by omega
        have pay := Nat.mul_le_mul_left (160 + 90 * start.input.length) credit
        rw [Nat.mul_add, Nat.mul_one] at pay
        unfold bodySteps at restTime
        omega
      · intro r held
        exact (rest.keeps r held).trans ((resumed.kept r held.2.2.1).trans
          ((round.kept r held.2.1).trans (dispatched.keeps r held.1)))
      · intro address outsideScratch outsideOutput
        have prefixWidth := rest.grows
        exact (rest.outside address outsideScratch outsideOutput).trans
          ((resumed.outside address outsideScratch).trans
            ((round.writes.outside address (fun i hi => by
              rw [byteArrayListLength] at hi
              exact outsideOutput i (Nat.lt_of_lt_of_le hi prefixWidth))).trans
              (dispatched.outside address outsideScratch)))

      · have tailPlan := rest.plan
        rw [resumed.exactMemory] at tailPlan
        have nextTrace : beforeNext = (firstTrace ++ roundTrace) ++ resumedTrace start level ending b.memory := by
          simp only [beforeNext, beforeResume, resumed.exactTrace]
        rw [nextTrace]
        exact .matched dispatchPlan prepared.previous round tailPlan

end Snappy.CompressBlock.RISCV64
