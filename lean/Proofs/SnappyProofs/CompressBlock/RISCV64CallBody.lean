import SnappyProofs.CompressBlock.RISCV64Initialize
import SnappyProofs.CompressBlock.RISCV64Small

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (Covers OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 21000000

def PublishKeeps (r : Reg) : Prop := r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 20

private theorem keepsSmall {r : Reg} (h : PublishKeeps r) : smallBodyKeeps r := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl := h <;> unfold smallBodyKeeps <;> decide

private theorem keepsLargeStart {r : Reg} (h : PublishKeeps r) : InitializeKeeps r := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl := h <;> unfold InitializeKeeps <;> decide

private theorem keepsLargeBody {r : Reg} (h : PublishKeeps r) : BodyKeeps r := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl := h <;>
    unfold BodyKeeps SearchKeeps RoundKeeps ResumeKeeps SuffixKeeps <;> decide

inductive CallBodyPlan (start : Call) : List Event → ByteArray → Prop where
  | small (short : start.input.length < 17) :
      CallBodyPlan start (Snappy.ReadLength.RISCV64.site start.code 40 4 :: smallTrace start) (smallEncoding start.input)
  | large {initial after : Cursor start} {initTrace trace : List Event} {level : Nat} {encoded : ByteArray}
      (long : 17 ≤ start.input.length) (initialized : InitializedLarge start initial after level initTrace)
      (body : BodyPlan start level 0 ByteArray.empty (.scan 1 32 (initialIndex start level)) after.memory encoded trace) :
      CallBodyPlan start (initTrace ++ trace) encoded

theorem CallBodyPlan.publicAgreement {left right : Call} (le : Entry image left) (re : Entry image right)
    (shared : PublicEq left right) {traceL traceR : List Event} {bytesL bytesR : ByteArray}
    (a : CallBodyPlan left traceL bytesL) (b : CallBodyPlan right traceR bytesR) :
    traceL = traceR ∧ bytesL = bytesR := by
  have sizes := publicLength shared
  cases a with
  | small short =>
    cases b with
    | small _ =>
      refine ⟨?_, congrArg smallEncoding shared.input⟩
      simp only [smallTrace, shared.code, shared.target, sizes, copyRun_public shared]
    | large long _ _ => omega
  | @large initial after initTrace trace level encoded long init tail =>
    cases b with
    | small short => omega
    | @large initial' after' initTrace' trace' level' encoded' long' other rest =>
      have chosen : level = level' :=
        init.selected.unique (by simpa only [← sizes] using other.selected)
      subst level'
      have sharedHash := initialIndex_public le re shared long level
      have table := initialTablesAgree init.ready.table other.ready.table
      rw [← sharedHash] at rest
      obtain ⟨sameTrace, sameOutput⟩ := tail.publicAgreement le re shared init.valid long table rest
      refine ⟨?_, sameOutput⟩
      rw [init.exactTrace, other.exactTrace, initializeTrace_public shared, sameTrace]

structure ReadyPublish (start : Call) (before after : Cursor start) (encoded : ByteArray)
    (past trace : List Event) : Prop where
  ran : Path image start.code trace before.machine after.machine
  cost : trace.length ≤ 12356 + bodySteps start.input.length 0
  pc : after.cpu.pc = start.code + 1024#64
  output : after.cpu.reg 21 = start.target + BitVec.ofNat 64 encoded.size
  keeps : ∀ r, PublishKeeps r → after.cpu.reg r = before.cpu.reg r
  readback : PrefixReadback start after.memory encoded
  outside : ∀ a, ¬start.scratchRegion.contains a 1 →
    (∀ i < encoded.size, a ≠ start.target + BitVec.ofNat 64 i) →
    after.memory.cells a = before.memory.cells a
  correct : SnappyReference.blockElementsEncoding start.input.toByteArray encoded
  tight : encoded.size ≤ start.input.length + start.input.length / 15 + 1
  owns : OwnsEvents (fun a => Borrowed start a 1) past trace
  plan : CallBodyPlan start trace encoded

/-- Execute both length-dispatch alternatives through the publication
instruction. Short blocks go straight to literal emission. Large blocks
run the initialized search, repeated copies and final suffix. -/
theorem callBody {start : Call} (entry : Entry image start) (a : Cursor start)
    (input : InputState start a) (past : List Event) :
    ∃ after : Cursor start, ∃ encoded trace, ReadyPublish start a after encoded past trace := by
  by_cases short : start.input.length < 17
  · obtain ⟨b, p0, bCPU, bMem⟩ := dispatch entry a input
    have branch : Retirement image start.code (Snappy.ReadLength.RISCV64.site start.code 40 4) a.machine b.machine :=
      dispatchEvent input ▸ p0
    have bPC : b.cpu.pc = start.code + 918#64 := by rw [bCPU]; simp [short]
    have held (r : Reg) : b.cpu.reg r = a.cpu.reg r := by rw [bCPU]; rfl
    have loadedLength : a.cpu.reg 18 = BitVec.ofNat 64 start.input.length := by rw [← input.count]; simp
    have ready : SmallState start b :=
      ⟨bPC, (held 9).trans input.source, (held 18).trans loadedLength, (held 21).trans input.output⟩
    obtain ⟨after, trace, emitted⟩ := smallEmit entry b ready short
    have correct := smallEncoding_correct start.input short
    refine ⟨after, smallEncoding start.input, _,
      ⟨.next branch emitted.run, ?_, emitted.pc, emitted.output, ?_, emitted.contents, ?_, correct, ?_, ?_, ?_⟩⟩
    · have cost := emitted.budget
      unfold bodySteps
      rw [Nat.sub_zero]
      have scale := Nat.mul_le_mul_right start.input.length (by omega : 7 ≤ 160 + 90 * start.input.length)
      simp only [List.length_cons]
      omega
    · intro r keep
      exact (emitted.keeps r (keepsSmall keep)).trans (held r)
    · intro address _ outside
      rw [emitted.outside address outside, bMem]
    · rw [smallEncoding_size]
      split <;> omega
    · exact (ownsInstructions start.code [(40, 4)] _ past).append (emitted.owns _)
    · rw [emitted.exactTrace]
      exact .small short
  · have large : 17 ≤ start.input.length := by omega
    obtain ⟨b, front, level, initialized⟩ := initializeLarge entry a input large
    obtain ⟨after, encoded, tail, completed⟩ := writeBody entry b initialized.valid large 0 ByteArray.empty initialized.context
      (.scan 1 32 (initialIndex start level) (by decide) initialized.ready) (past ++ front)
      (fun i hi => (initialized.covered i hi).prepend)
    refine ⟨after, encoded, front ++ tail, ⟨Path.append initialized.ran completed.ran, ?_, completed.pc,
      completed.cursor, ?_, completed.readback, ?_, completed.correct, completed.tight,
      (initialized.owns past).append completed.owns, .large large initialized completed.plan⟩⟩
    · rw [List.length_append]
      have before := initialized.cost
      have after := completed.cost
      omega
    · intro r keep
      exact (completed.keeps r (keepsLargeBody keep)).trans (initialized.kept r (keepsLargeStart keep))
    · intro address outsideScratch outsideOutput
      exact (completed.outside address outsideScratch outsideOutput).trans (initialized.outside address outsideScratch)

end Snappy.CompressBlock.RISCV64
