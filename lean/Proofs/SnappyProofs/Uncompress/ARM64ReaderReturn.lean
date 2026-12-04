import SnappyProofs.Uncompress.ARM64ReaderEntry
import SnappyProofs.Uncompress.ARM64Capacity

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (prelude prelude_placement)
open Snappy.ReadLength.ARM64 (callABI callerFrame)
open SnappyProofs.ARM64Memory

theorem reader_saved_output (s : Invocation) :
    (readerStart s).cpu.readReg64 .x19 = (prelude s.cpu).readReg64 .x1 := by
  simp [readerStart, calledReader, readerArguments, Snappy.GetUncompressedLength.ARM64.makeSpan,
    State.writeReg64, State.readReg64, RegFile.write, RegFile.read, State.advancePC, State.setPC, State.setMem]

theorem returned_stack {s : Invocation} {finish : ReaderState} (abi : callABI (readerStart s) finish) :
    finish.cpu.sp = (frameRegion s).base :=
  (congrArg State.sp abi.1).trans (prelude_placement s.cpu).1

theorem returned_output {s : Invocation} {finish : ReaderState} (entry : Entry s)
    (abi : callABI (readerStart s) finish) : finish.cpu.readReg64 .x19 = s.outputBase := by
  have kept := congrArg (fun cpu => cpu.readReg64 .x19) abi.1
  change finish.cpu.readReg64 .x19 = (readerStart s).cpu.readReg64 .x19 at kept
  exact kept.trans ((reader_saved_output s).trans ((prelude_placement s.cpu).2.2.2.2.trans entry.outputPointer))

theorem returned_pc {s : Invocation} {finish : ReaderState} (abi : callABI (readerStart s) finish) :
    finish.cpu.pc = s.cpu.pc + 60#64 := abi.2

theorem reader_result_changes {s : Invocation} {finish : ReaderState}
    (reference : Snappy.ReadLength.ARM64.callReference (readerStart s) finish) :
    CellsWithin (frameRegion s) s.cpu.mem finish.cpu.mem := by
  let initial := (readerStart s).cpu.mem
  cases preamble : SnappyReference.readLength s.bytes.toList with
  | none =>
    have exactRef : finish.cpu.readReg64 .x0 = 2 ∧ finish.cpu.mem = initial := by
      simpa only [initial, Snappy.ReadLength.ARM64.callReference, readerStart, readerPlacement, preamble] using reference
    rw [exactRef.2]
    exact readerStart_changes
  | some answer =>
    obtain ⟨n, consumed⟩ := answer
    let dest := (frameRegion s).base
    let low := initial.write64 (dest + 112#64) (BitVec.ofNat 64 n)
    have exactRef : finish.cpu.readReg64 .x0 = 0 ∧
        finish.cpu.mem = low.write64 (dest + 112#64 + 8#64) (BitVec.ofNat 64 consumed) := by
      simpa only [initial, low, dest, Snappy.ReadLength.ARM64.callReference, readerStart, readerPlacement, readerResult, preamble] using reference
    rw [exactRef.2, BitVec.add_assoc dest 112#64, show 112#64 + 8#64 = 120#64 by rfl]
    exact readerStart_changes.trans
      ((CellsWithin.write64 _ _ _ _ (word_in_frame s 112 (by decide))).trans
        (CellsWithin.write64 _ _ _ _ (word_in_frame s 120 (by decide))))

theorem reader_after_image {s : Invocation} {finish : ReaderState} (entry : Entry s)
    (reference : Snappy.ReadLength.ARM64.callReference (readerStart s) finish) :
    Loaded s.cpu.pc finish.cpu.mem := by
  have framed := reader_result_changes reference
  apply loaded_of_cells entry.wrapperImage framed.perm
  intro index lane bound
  have wrapperValid := entry.valid (wrapperRegion s) (by simp [immutableRegions])
  have stackValid := entry.valid (frameRegion s) (by simp)
  have apart := entry.stackSeparate (wrapperRegion s) (by simp [immutableRegions])
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply framed.outside_region (other := wrapperRegion s) stackValid wrapperValid apart
  change 4 * index.val + lane < 4 * Image.arm64Words.length
  have within := index.isLt
  omega

theorem reader_length_values {s : Invocation} {finish : ReaderState} {n used : Nat}
    (preamble : SnappyReference.readLength s.bytes.toList = some (n, used))
    (reference : Snappy.ReadLength.ARM64.callReference (readerStart s) finish) :
    finish.cpu.readReg64 .x0 = 0#64 ∧
      finish.cpu.mem.read64 ((frameRegion s).base + 112#64) = BitVec.ofNat 64 n ∧
      finish.cpu.mem.read64 ((frameRegion s).base + 120#64) = BitVec.ofNat 64 used := by
  let initial := (readerStart s).cpu.mem
  let dest := (frameRegion s).base
  let low := initial.write64 (dest + 112#64) (BitVec.ofNat 64 n)
  have exactRef : finish.cpu.readReg64 .x0 = 0 ∧
      finish.cpu.mem = low.write64 (dest + 112#64 + 8#64) (BitVec.ofNat 64 used) := by
    simpa only [initial, low, dest, Snappy.ReadLength.ARM64.callReference, readerStart, readerPlacement, readerResult, preamble] using reference
  rw [exactRef.2, BitVec.add_assoc dest 112#64, show 112#64 + 8#64 = 120#64 by rfl]
  refine ⟨exactRef.1, ?_, write64_read64_same low _ _⟩
  have unchanged := write64_read64_slot low dest (BitVec.ofNat 64 used) 112 120
      (by decide) (by decide) (by decide) (by decide)
  rw [ite_eq_right (by decide : 112 ≠ 120)] at unchanged
  exact unchanged.trans (write64_read64_same initial _ _)

theorem reader_keeps_span {s : Invocation} {finish : ReaderState} {n used : Nat}
    (preamble : SnappyReference.readLength s.bytes.toList = some (n, used))
    (reference : Snappy.ReadLength.ARM64.callReference (readerStart s) finish)
    (offset : Nat) (valid : offset < 112) (aligned : offset % 8 = 0) :
    finish.cpu.mem.read64 ((frameRegion s).base + BitVec.ofNat 64 offset) =
      (readerStart s).cpu.mem.read64 ((frameRegion s).base + BitVec.ofNat 64 offset) := by
  let base := (frameRegion s).base
  let initial := (readerStart s).cpu.mem
  let low := initial.write64 (base + 112#64) (BitVec.ofNat 64 n)
  have exactRef : finish.cpu.readReg64 .x0 = 0 ∧
      finish.cpu.mem = low.write64 (base + 112#64 + 8#64) (BitVec.ofNat 64 used) := by
    simpa only [initial, low, base, Snappy.ReadLength.ARM64.callReference, readerStart,
      readerPlacement, readerResult, preamble] using reference
  rw [exactRef.2, BitVec.add_assoc base 112#64, show 112#64 + 8#64 = 120#64 by rfl]
  have high := write64_read64_slot low base (BitVec.ofNat 64 used) offset 120 (by omega)
    (by decide) aligned (by decide)
  have first := write64_read64_slot initial base (BitVec.ofNat 64 n) offset 112 (by omega)
    (by decide) aligned (by decide)
  rw [ite_eq_right (by omega : offset ≠ 120)] at high
  rw [ite_eq_right (by omega : offset ≠ 112)] at first
  exact high.trans first

end Snappy.Uncompress.ARM64
