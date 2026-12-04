import SnappyProofs.CompressBlock.ARM64Start
import SnappyProofs.CompressBlock.ARM64SearchFinish
import SnappyProofs.CompressBlock.ARM64Release
import SnappyProofs.CompressBlock.ARM64PermFrame

namespace Snappy.CompressBlock.ARM64

open Arm64
open SnappyProofs.ARM64Memory

structure LargeCall (base : Addr) (s : State) : Prop where
  entry : LargeEntry base s
  cursorWrite : s.mem.canWrite (s.readReg64 .x2) 8 = true
  cursorCode : ∀ i < 8, OutsideCode base (s.readReg64 .x2 + BitVec.ofNat 64 i)
  cursorOutput : ∀ i < 8, ∀ j < tightOutput (callCount s),
    callOutput s + BitVec.ofNat 64 j ≠ s.readReg64 .x2 + BitVec.ofNat 64 i
  returnOutside : ReturnOutside base s

/-- Arbitrary admitted large blocks terminate at their actual return
address and publish a cursor delimiting a valid EthLib encoding. -/
theorem large_call {base : Addr} {s : State} (call : LargeCall base s) :
    ∃ final bytes count trace, Invocation base s final count trace ∧
      final.readReg64 .x0 = 0 ∧ final.status = .Running ∧
      spanBytes final.mem (callOutput s) bytes.size = bytes.toList ∧
      final.mem.read64 (s.readReg64 .x2) = callOutput s + BitVec.ofNat 64 bytes.size ∧
      SnappyReference.blockElementsEncoding (callInput s) bytes ∧
      (∀ loc, Away (callOutput s) bytes.size loc → Away (s.readReg64 .x1) 32768 loc →
        Away (s.readReg64 .x2) 8 loc → final.mem.cells loc = s.mem.cells loc) ∧ count ≤ retirementBound (callCount s) ∧
      final.readReg64 .x5 = callOutput s + BitVec.ofNat 64 bytes.size ∧
      bytes.size ≤ callCount s + callCount s / 15 + 1 := by
  obtain ⟨level, fit, start, setup, state, initializedMemory⟩ := start_search call.entry
  obtain ⟨ready, bytes, finished⟩ := search_finishes state
  let prefixPath := setup.append finished.ran
  have context : PreservesAbi s ready := (Within.fetched prefixPath).abi
  have cursor : ready.readReg64 .x2 = s.readReg64 .x2 := context.cursorPointer
  have writable : ready.mem.canWrite (ready.readReg64 .x2) 8 = true := by
    rw [cursor]
    exact (allPerm_eq (Within.fetched prefixPath).permissions _ _ _).trans call.cursorWrite
  have awayCode : ∀ i < 8, OutsideCode base (ready.readReg64 .x2 + BitVec.ofNat 64 i) := by
    rw [cursor]
    exact call.cursorCode
  obtain ⟨final, _, status, memory, _, _, live, release, outputRegister⟩ :=
    release_steps finished.image finished.running finished.atRelease writable awayCode
  have link : ready.readReg64 .lr = s.readReg64 .lr := context.link
  have ret : ReturnOutside base ready := by
    intro i
    rw [link]
    exact call.returnOutside i
  obtain ⟨returnTrace, returned⟩ := release ret
  obtain ⟨count, trace, invoked, budget⟩ := Within.prepend prefixPath call.returnOutside returned
  have out : ready.readReg64 .x5 = callOutput s + BitVec.ofNat 64 bytes.size := finished.cursor
  have b : SnappyReference.blockElementsEncoding (callInput s) bytes := finished.reference
  have tight := finished.tight
  change bytes.size ≤ (callInput s).size + (callInput s).size / 15 + 1 at tight
  rw [callInput_size] at tight
  have size : bytes.size ≤ tightOutput (callCount s) := by
    have div : callCount s / 15 ≤ callCount s / 6 := by omega
    unfold tightOutput outputBudget
    omega
  refine ⟨final, bytes, count, trace, invoked, status, live, ?_, ?_, b, ?_, ?_, outputRegister.trans out, tight⟩
  · have contents : spanBytes ready.mem (callOutput s) bytes.size = bytes.toList := finished.output
    rw [← contents]
    apply spanBytes_eq_of_cells
    intro j hi
    rw [memory, cursor]
    apply write64_cells_outside
    exact fun i fit => call.cursorOutput i fit j (by omega)
  · rw [memory, cursor, write64_read64_same]
    exact out
  · intro loc outputAway tableAway slotAway
    rw [memory, cursor, write64_cells_outside _ _ _ _ slotAway]
    have writes := initializedMemory.trans finished.effects (Nat.zero_le _)
    exact writes loc outputAway tableAway
  · have visible : count ≤ 6214 + 15 * callCount s +
        (matchRoundBudget (callInput s).size * ((callInput s).size - (start.readReg64 .x9).toNat) +
          (19 + 6 * (callInput s).size)) + 3 := budget
    rw [callInput_size] at visible
    have rounds := Nat.mul_le_mul_left (matchRoundBudget (callCount s))
      (Nat.sub_le (callCount s) (start.readReg64 .x9).toNat)
    unfold matchRoundBudget at visible rounds
    unfold retirementBound
    omega

end Snappy.CompressBlock.ARM64
