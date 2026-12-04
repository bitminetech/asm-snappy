import SnappyProofs.Uncompress.ARM64Saved
import SnappyProofs.Uncompress.ARM64Publish

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (ByteView OutputByte PreservesAbi stableState)
open Snappy.ReadLength.ARM64 (Region)
open Snappy.GetUncompressedLength.ARM64 (stackBase StackReadable StackSaved stackRegisters)
open SnappyProofs.ARM64Memory

structure BlockReturn (s : Invocation) (state finish : State) (declared used : Nat) : Prop where
  before : DecodeReady s state declared used
  layout : DecoderLayout s (calledBlock s.cpu.pc state) declared used
  answer : Snappy.UncompressBlock.ARM64.returnedReference (calledBlock s.cpu.pc state) finish
  abi : PreservesAbi (calledBlock s.cpu.pc state) finish

theorem block_return_pc {s : Invocation} {state finish : State} {declared used : Nat}
    (fact : BlockReturn s state finish declared used) :
    finish.pc = s.cpu.pc + 124#64 :=
  fact.answer.1.trans (fact.abi.link.trans fact.layout.link)

theorem block_return_sp {s : Invocation} {state finish : State} {declared used : Nat}
    (fact : BlockReturn s state finish declared used) :
    finish.sp = (frameRegion s).base := by
  have kept := congrArg State.sp fact.abi.stable
  exact kept.trans fact.layout.stack

theorem block_return_output {s : Invocation} {state finish : State} {declared used : Nat}
    (fact : BlockReturn s state finish declared used) :
    finish.readReg64 .x19 = s.outputBase := by
  have old := (calledBlock_registers s.cpu.pc state).2.2.1.trans fact.before.outputReg
  have stable := fact.abi.registers 19 (by decide)
  exact stable.trans old

theorem block_preserves_stack_cell {s : Invocation} {state finish : State} {declared used : Nat}
    (entry : Entry s) (fact : BlockReturn s state finish declared used) {address : Addr}
    (whereAddr : ByteIn (frameRegion s) address) :
    finish.mem.cells address = (calledBlock s.cpu.pc state).mem.cells address := by
  apply fact.answer.2.2.1
  intro written
  have output := output_inside entry fact.before.capacity fact.layout written
  exact bytes_disjoint (entry.valid _ (by simp)) (entry.valid _ (by simp))
    (entry.stackSeparate _ (by simp)) whereAddr output

theorem block_preserves_stack_read {s : Invocation} {state finish : State} {declared used : Nat}
    (entry : Entry s) (fact : BlockReturn s state finish declared used) : StackReadable finish.mem finish.sp := by
  let cpu := calledBlock s.cpu.pc state
  intro offset within
  rw [block_return_sp fact]
  have old : cpu.mem.canRead ((frameRegion s).base + BitVec.ofNat 64 offset) 8 = true :=
    (decoder_changes fact.before).readable _ _ (entry.frameRead offset within)
  apply (read_bytes _ _ _).mpr
  intro i inWord
  have original := (read_bytes _ _ _).mp old i inWord
  have same := block_preserves_stack_cell entry fact (word_in_frame s offset within i inWord)
  simpa [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree, same] using original

theorem block_keeps_stack_word {s : Invocation} {state finish : State} {declared used : Nat}
    (entry : Entry s) (fact : BlockReturn s state finish declared used) {offset : Nat} (fits : offset + 8 ≤ 128) :
    finish.mem.read64 ((frameRegion s).base + BitVec.ofNat 64 offset) =
      (calledBlock s.cpu.pc state).mem.read64 ((frameRegion s).base + BitVec.ofNat 64 offset) := by
  apply read64_eq_of_cells
  intro i hi
  exact block_preserves_stack_cell entry fact (word_in_frame s offset fits i hi)

theorem block_keeps_saved {s : Invocation} {state finish : State} {declared used : Nat}
    (entry : Entry s) (fact : BlockReturn s state finish declared used) (stored : StackSaved s.cpu state.mem) :
    StackSaved s.cpu finish.mem := by
  intro index
  have within : 8 * index.val + 8 ≤ 128 := by have n : index.val < 12 := index.isLt; omega
  exact (block_keeps_stack_word entry fact within).trans
    (decoder_stack_saved fact.before stored index)

theorem block_preserves_wrapper {s : Invocation} {state finish : State} {declared used : Nat}
    (entry : Entry s) (fact : BlockReturn s state finish declared used)
    (image : Loaded s.cpu.pc (calledBlock s.cpu.pc state).mem) : Loaded s.cpu.pc finish.mem := by
  apply loaded_of_cells image fact.answer.2.2.2.1
  intro site i hi
  apply fact.answer.2.2.1
  intro written
  have output := output_inside entry fact.before.capacity fact.layout written
  have cod : ByteIn (wrapperRegion s)
      (s.cpu.pc + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 i) := by
    refine ⟨4 * site.val + i, ?_, ?_⟩
    · change 4 * site.val + i < 4 * Image.arm64Words.length
      have within := site.isLt
      omega
    · rw [BitVec.ofNat_add, BitVec.add_assoc]
      rfl
  exact bytes_disjoint (entry.valid _ (by simp)) (entry.valid _ (by simp [immutableRegions]))
    (entry.outputSeparate _ (by simp [immutableRegions])) output cod

def OutputOwnership (s : Invocation) (address : Addr) : Prop :=
  ByteIn (frameRegion s) address ∨ ByteIn (outputRegion s) address

theorem block_writes_inside {s : Invocation} {state finish : State} {declared used : Nat}
    (entry : Entry s) (fact : BlockReturn s state finish declared used) {address : Addr}
    (outside : ¬ OutputOwnership s address) : finish.mem.cells address = s.cpu.mem.cells address :=
  (fact.answer.2.2.1 address (fun written =>
    outside (.inr (output_inside entry fact.before.capacity fact.layout written)))).trans
    ((decoder_changes fact.before).cells address (fun frame => outside (.inl frame)))

theorem block_returns_reference {s : Invocation} {state finish : State} {declared used : Nat}
    (entry : Entry s) (fact : BlockReturn s state finish declared used)
    (parsed : readerAnswer s = some (declared, used)) :
    match SnappyReference.uncompressBlock (s.bytes.toList.drop used) declared with
    | .ok bytes => finish.readReg64 .x0 = 0 ∧ ByteView finish.mem (s.outputBase + 24#64) bytes
    | .error _ => finish.readReg64 .x0 = 2 := by
  have source := decoder_reads_suffix entry parsed fact.before
  have result := fact.answer.2.2.2.2
  unfold Snappy.UncompressBlock.ARM64.reference at result
  rw [source, fact.layout.outSize] at result
  split
  next bytes replay =>
    rw [replay, fact.layout.outBase] at result
    exact ⟨result.1, result.2.1⟩
  next _ replay => rwa [replay] at result

end Snappy.Uncompress.ARM64
