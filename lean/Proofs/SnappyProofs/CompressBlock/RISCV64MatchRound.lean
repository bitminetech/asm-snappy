import SnappyProofs.CompressBlock.RISCV64OutputPlan
import SnappyProofs.CompressBlock.RISCV64MatchPlan
import SnappyProofs.CompressBlock.RISCV64MatchLiteral
import SnappyProofs.CompressBlock.RISCV64Match

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)
open EthLib.Networking.Snappy

set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

def RoundKeeps (r : Reg) : Prop :=
  r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 16 ∧ r ≠ 21 ∧ r ≠ 25 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30

def roundEncoded (start : Call) (emitted : ByteArray) (pending position candidate length : Nat) : ByteArray :=
  emitCopies (position - candidate) (matchLiteralBytes start emitted pending position) length

structure MatchRound (start : Call) (before after : Cursor start) (emitted : ByteArray)
    (level pending position candidate length : Nat) (trace : List Event) : Prop where
  ran : Path image start.code trace before.machine after.machine
  cost : trace.length ≤ 40 + 36 * start.input.length
  pc : after.cpu.pc = start.code + 594#64
  minLength : 4 ≤ length
  fits : position + length ≤ start.input.length
  endReg : after.cpu.reg 25 = BitVec.ofNat 64 (position + length)
  output : after.cpu.reg 21 =
    start.target + BitVec.ofNat 64 (roundEncoded start emitted pending position candidate length).size
  kept : ∀ r, RoundKeeps r → after.cpu.reg r = before.cpu.reg r
  table : ValidTable start after.memory level (position + 1)
  writes : OutputWrites before.memory after.memory start.target
    (roundEncoded start emitted pending position candidate length).toList
  certificate : CertifiedPrefix start.input.toByteArray
    (roundEncoded start emitted pending position candidate length) (position + length)
  owns : ∀ past, OwnsEvents (fun a => Borrowed start a 1) past trace
  tableRead : ∀ i < tableCapacity level, after.memory.read16 (tableSlot start i) = before.memory.read16 (tableSlot start i)
  planned : ∃ b c : Cursor start, ∃ middle : List Event,
    Matched start b c position candidate length middle ∧
    trace = matchLiteralTrace start emitted pending position ++
      (middle ++ copiesTrace start (position - candidate) length (matchLiteralBytes start emitted pending position).size)

private theorem inputList (start : Call) : start.input.toByteArray.toList = start.input := by
  simp [EthLib.Base.toList_eq_data_toList]

private theorem matchedInput {start : Call} (entry : Entry image start)
    {position candidate length : Nat} (earlier : candidate < position)
    (matchByte : ∀ i < length,
      start.memory.read8 (start.source + BitVec.ofNat 64 (candidate + i)) =
        start.memory.read8 (start.source + BitVec.ofNat 64 (position + i))) :
    ∀ (j : Nat) (_ : position ≤ j) (_ : j < position + length)
      (a : j < start.input.toByteArray.toList.length)
      (b : j - (position - candidate) < start.input.toByteArray.toList.length),
      start.input.toByteArray.toList[j] = start.input.toByteArray.toList[j - (position - candidate)] := by
  intro j beginning ending a b
  have currentFits : j < start.input.length := by simpa only [inputList] using a
  have earlierFits : j - (position - candidate) < start.input.length := by simpa only [inputList] using b
  have current := entry.bytes j start.input[j] (List.getElem?_eq_some_iff.mpr ⟨currentFits, rfl⟩)
  have prior := entry.bytes (j - (position - candidate)) start.input[j - (position - candidate)]
    (List.getElem?_eq_some_iff.mpr ⟨earlierFits, rfl⟩)
  have same := matchByte (j - position) (by omega)
  rw [show candidate + (j - position) = j - (position - candidate) by omega,
    Nat.add_sub_of_le beginning, prior, current] at same
  simp only [inputList]
  exact UInt8.toBitVec_inj.mp same.symm

/-- Execute the pending literal and one complete matching copy, and
extend the prefix's EthLib decoding certificate with the actual bytes. -/
theorem writeMatchRound {start : Call} (entry : Entry image start) (a : Cursor start)
    {level pending position candidate : Nat} {emitted : ByteArray} (valid : level ≤ 6)
    (context : BodyContext start a level pending emitted)
    (ready : MatchReady start a level pending position candidate) :
    ∃ after : Cursor start, ∃ length trace, MatchRound start a after emitted level pending position candidate length trace := by
  obtain ⟨b, literal⟩ := prepareMatchLiteral entry a valid context ready
  obtain ⟨c, length, matchTrace, matched⟩ := findMatch entry b position candidate ready.previous ready.inside
    ready.word literal.pc literal.source literal.sourceLength literal.index literal.candidateRegister
  let prior := matchLiteralBytes start emitted pending position
  let distance := position - candidate
  have current := ready.previous
  have count := entry.count
  have endFit := matched.within
  have posFit := ready.inside
  have beforePos := ready.ordered
  have minMatch := matched.advance
  have proof : CertifiedPrefix start.input.toByteArray (roundEncoded start emitted pending position candidate length)
      (position + length) :=
    context.cert.advance beforePos (by rw [inputArraySize]; omega) (by simpa using endFit) minMatch
      (by omega) (by unfold copyTwoOffsetBound; omega) (by omega) (matchedInput entry current matched.matched)
  have cap := outputRoom proof
  have outputCourse : (roundEncoded start emitted pending position candidate length).size =
      prior.size + (copiesBytes distance length).length := emitCopiesSize prior length distance
  rw [outputCourse] at cap
  have cOut : c.cpu.reg 21 = start.target + BitVec.ofNat 64 prior.size :=
    (matched.keeps 21 (by unfold MatchKeeps; decide)).trans literal.cursor
  obtain ⟨after, copied⟩ := writeCopies entry c length distance prior.size matched.advance (by omega)
    (by unfold distance; omega) matched.pc matched.lengthReg matched.distance cOut cap
  have additional := copied.writes
  rw [matched.stable, ← byteArrayListLength] at additional
  have bounds := entry.regions start.targetRegion (by simp)
  unfold Snappy.ReadLength.RISCV64.Region.valid at bounds
  have combined := literal.writes.append additional (by rw [byteArrayListLength]; exact Nat.le_trans cap (by omega))
  have output : OutputWrites a.memory after.memory start.target (roundEncoded start emitted pending position candidate length).toList := by
    rw [roundEncoded, toList_emittedCopies]
    exact combined
  have previousTable : ValidTable start c.memory level (position + 1) := by
    rw [matched.stable]
    exact literal.table
  refine ⟨after, length, _, ⟨Path.append literal.ran (Path.append matched.ran copied.ran),
    ?_, copied.pc, matched.advance, matched.within, ?_, ?_, ?_, ?_, output, proof, ?_, ?_, ?_⟩⟩
  · have writeTime := copied.cost
    have matchTime := matched.steps
    have literalTime := literal.cost
    simp only [List.length_append]
    omega
  · exact (copied.keeps 25 (by decide) (by decide) (by decide) (by decide)).trans matched.endReg
  · rw [copied.cursor, outputCourse]
  · intro r rKeep
    obtain ⟨p5, p6, p7, p16, p21, p25, p28, p29, p30⟩ := rKeep
    exact (copied.keeps r p5 p6 p21 p29).trans ((matched.keeps r ⟨p5, p6, p7, p16, p25, p28, p29, p30⟩).trans
      (literal.keeps r ⟨p5, p6, p7, p21⟩))
  · exact outputTablePreserved entry valid previousTable copied.writes cap
  · intro past
    exact (literal.owns past).append ((matched.owns _).append (copied.owns _))

  · intro i inside
    have written : OutputWrites a.memory after.memory (start.target + BitVec.ofNat 64 0)
        (roundEncoded start emitted pending position candidate length).toList := by simpa using output
    apply outputTableWord entry valid inside written
    simpa only [Nat.zero_add, byteArrayListLength] using outputRoom proof
  · exact ⟨b, c, matchTrace, matched, rfl⟩

theorem MatchRound.publicAgreement {left right : Call} (le : Entry image left) (re : Entry image right)
    (shared : PublicEq left right) {emitted : ByteArray} {level pending position candidate lenL lenR : Nat}
    (earlier : candidate < position)
    {first finalL : Cursor left} {second finalR : Cursor right} {traceL traceR : List Event}
    (planL : MatchRound left first finalL emitted level pending position candidate lenL traceL)
    (planR : MatchRound right second finalR emitted level pending position candidate lenR traceR) :
    lenL = lenR ∧ traceL = traceR ∧
      roundEncoded left emitted pending position candidate lenL =
        roundEncoded right emitted pending position candidate lenR := by
  obtain ⟨a, b, firstTrace, matchedL, wholeL⟩ := planL.planned
  obtain ⟨c, d, secondTrace, matchedR, wholeR⟩ := planR.planned
  obtain ⟨length, middle⟩ := matchedL.publicAgreement le re shared earlier matchedR
  subst lenR
  refine ⟨rfl, ?_, ?_⟩
  · rw [wholeL, wholeR, matchLiteralTrace_public shared, middle, matchLiteralBytes_public shared, copiesTrace_public shared]
  · rw [roundEncoded, roundEncoded, matchLiteralBytes_public shared]

end Snappy.CompressBlock.RISCV64
