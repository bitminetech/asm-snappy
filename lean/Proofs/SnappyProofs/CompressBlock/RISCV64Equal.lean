import SnappyProofs.CompressBlock.RISCV64Expected
import SnappyProofs.CompressBlock.RISCV64Verified

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Access Event)
open Snappy.GetUncompressedLength.RISCV64 (containedAt)

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

private theorem readableByte {s : Call} (entry : Entry image s) {address : Addr} {width i : Nat}
    (a : Readable s address width) (inside : i < width) : Readable s (address + BitVec.ofNat 64 i) 1 := by
  rcases a with (descriptor | source | cursor) | table | stack
  · exact .inl (.inl (containedAt (entry.regions s.spanRegion (by simp)) descriptor inside).2)
  · exact .inl (.inr (.inl (containedAt (entry.regions s.inputRegion (by simp)) source inside).2))
  · exact .inl (.inr (.inr (containedAt (entry.regions s.cursorRegion (by simp)) cursor inside).2))
  · exact .inr (.inl (containedAt (entry.regions s.scratchRegion (by simp)) table inside).2)
  · exact .inr (.inr (containedAt (entry.regions s.stackRegion (by simp)) stack inside).2)

private theorem usedByte {s : Call} (entry : Entry image s) {a : Access}
    (access : Within image s a) {i : Nat} (inside : i < a.size) : ByteUsed s (a.address + BitVec.ofNat 64 i) := by
  cases kind : a.kind with
  | fetch =>
    rw [Within, kind] at access
    exact .inr (.inr (containedAt (entry.regions (image.region s.code) (by simp)) access inside).2)
  | read =>
    rw [Within, kind] at access
    exact .inr (.inl (readableByte entry access inside))
  | write =>
    rw [Within, kind] at access
    exact .inl (byteOfWrite entry access inside).2

private theorem concurrentScope {a b : Call} (le : Entry image a) (re : Entry image b)
    {left right : List Event} (withinL : ∀ event ∈ left, ∀ op ∈ event, Within image a op)
    (withinR : ∀ event ∈ right, ∀ op ∈ event, Within image b op) (compatible : Compatible a b) :
    ConcurrentFootprint left right := by
  intro event listed other seen x found y used writes i iFits j jFits eq
  have sent := withinL event listed x found
  have seen := withinR other seen y used
  rcases writes with fromLeft | fromRight
  · rw [Within, fromLeft] at sent
    apply compatible.1 _ (byteOfWrite le sent iFits).2
    rw [eq]
    exact usedByte re seen jFits
  · rw [Within, fromRight] at seen
    apply compatible.2 _ (byteOfWrite re seen jFits).2
    rw [← eq]
    exact usedByte le sent iFits

private theorem invocationWitness {start final : CallState} {steps : Nat} {trace : List Event}
    (entry : ownedEntry start) (ran : callRuns start final steps trace) :
    ∃ after : Cursor start.call, ∃ output, CompletedCall start.call after output trace ∧ after.machine = final.machine := by
  obtain ⟨after, output, expectedTrace, actual⟩ := compressBlockCall entry.2
  have replay := ran.2.2.1
  rw [entry.1] at replay
  have done : ReturnsOutside start.call.code final.machine :=
    ⟨_, ran.2.2.2, entry.2.linkOutside⟩
  have verifiedDone : ReturnsOutside start.call.code after.machine :=
    ⟨_, after.registers.pc, actual.returned.symm ▸ entry.2.linkOutside⟩
  obtain ⟨traceEq, stateEq⟩ := completedPathUnique
    (entry.2.regions (image.region start.call.code) (by simp)) actual.ran replay verifiedDone done
  exact ⟨after, output, traceEq ▸ actual, stateEq⟩

private theorem CompletedCall.observed {s : Call} {after : Cursor s} {bytes : ByteArray} {trace : List Event}
    (call : CompletedCall s after bytes trace) : ObservedBlock s after.machine bytes :=
  ⟨after.memory, after.permissions, after.ram, call.published, call.contents⟩

theorem proveEqual : expected := by
  change SnappyProofs.Equal contract
  constructor
  · intro start entry
    obtain ⟨after, output, trace, complete⟩ := compressBlockCall entry.2
    refine ⟨⟨start.call, after.machine⟩, trace.length, trace, rfl, rfl, ?_, ?_⟩
    · rw [entry.1]
      exact complete.ran
    · exact after.registers.pc.trans (congrArg some complete.returned)
  · intro start final steps trace entry replay
    obtain ⟨after, bytes, complete, ordinary⟩ := invocationWitness entry replay
    have observed : ObservedBlock start.call final.machine bytes := ordinary ▸ complete.observed
    have status : readGpr final.machine 10 = some 0#64 := by
      rw [← ordinary, after.registers.gprs 10, complete.status]
    have footprint := after.completedScope entry.2 complete.ran complete.returned
    refine ⟨?_, ⟨status, bytes, observed, complete.correct, complete.tight⟩,
      ⟨footprint, complete.owns, ?_, ?_⟩, ⟨?_, replay.2.2.2⟩, ?_⟩
    · rw [replay.2.1]
      exact complete.cost
    · refine ⟨bytes, observed, ?_⟩
      intro address noCursor noScratch noStack noOutput
      rw [← ordinary, entry.1]
      exact (complete.outside address noCursor noScratch noStack noOutput).2
    · intro other ended count events owned replayed disjoint
      obtain ⟨otherAfter, _, verified, _⟩ := invocationWitness owned replayed
      exact concurrentScope entry.2 owned.2 footprint
        (otherAfter.completedScope owned.2 verified.ran verified.returned) disjoint
    · intro reg preserved
      rw [← ordinary, after.registers.gprs reg, complete.abi reg preserved]
    · change SystemRegistersAgree start.machine final.machine
      rw [← ordinary, entry.1]
      exact after.system
  · intro left right finalL finalR countL countR traceL traceR entryL entryR shared runL runR
    obtain ⟨_, _, first, _⟩ := invocationWitness entryL runL
    obtain ⟨_, _, second, _⟩ := invocationWitness entryR runR
    have traces := (first.publicAgreement entryL.2 entryR.2 shared second).1
    exact ⟨runL.2.1.trans ((congrArg List.length traces).trans runR.2.1.symm), traces⟩
  · intro left right finalL finalR countL countR traceL traceR entryL entryR shared runL runR
    obtain ⟨afterL, bytesL, first, stateL⟩ := invocationWitness entryL runL
    obtain ⟨afterR, bytesR, second, stateR⟩ := invocationWitness entryR runR
    obtain ⟨traceEq, bytesEq⟩ := first.publicAgreement entryL.2 entryR.2 shared second
    have sameStatus : readGpr finalL.machine 10 = readGpr finalR.machine 10 := by
      rw [← stateL, ← stateR, afterL.registers.gprs 10, afterR.registers.gprs 10, first.status, second.status]
    refine ⟨runL.2.1.trans ((congrArg List.length traceEq).trans runR.2.1.symm), traceEq, sameStatus, bytesL, ?_, ?_⟩
    · rw [runL.1, ← stateL]
      exact first.observed
    · rw [runR.1, ← stateR, bytesEq]
      exact second.observed

end Snappy.CompressBlock.RISCV64

theorem RISCV64.snappy_compress_block.equal : Snappy.CompressBlock.RISCV64.expected :=
  Snappy.CompressBlock.RISCV64.proveEqual
