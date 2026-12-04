import SnappyProofs.CompressBlock.RISCV64Call

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree containedAt)

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

private theorem prologueTrace_public {left right : Call} (shared : PublicEq left right) :
    prologueTrace left = prologueTrace right := by
  have events : frameSaveEvent left = frameSaveEvent right := by
    funext i
    simp only [frameSaveEvent, frameAddress, Call.stackRegion, shared.code, shared.stack]
  simp only [prologueTrace, events, shared.code]

private theorem inputTrace_public {left right : Call} (shared : PublicEq left right) :
    inputTrace left = inputTrace right := by
  simp only [inputTrace, shared.code, shared.descriptor, shared.cursor]

private theorem publicationTrace_public {left right : Call} (shared : PublicEq left right) :
    publicationTrace left = publicationTrace right := by
  have events : restoreEvent left = restoreEvent right := by
    funext i
    simp only [restoreEvent, frameAddress, Call.stackRegion, shared.code, shared.stack]
  simp only [publicationTrace, events, shared.code, shared.cursor]

theorem CompletedCall.publicAgreement {left right : Call} (le : Entry image left) (re : Entry image right)
    (shared : PublicEq left right) {afterL : Cursor left} {afterR : Cursor right}
    {bytesL bytesR : ByteArray} {traceL traceR : List Event}
    (a : CompletedCall left afterL bytesL traceL) (b : CompletedCall right afterR bytesR traceR) :
    traceL = traceR ∧ bytesL = bytesR := by
  obtain ⟨coreL, planL, completeL⟩ := a.plan
  obtain ⟨coreR, planR, completeR⟩ := b.plan
  obtain ⟨traces, encoding⟩ := planL.publicAgreement le re shared planR
  exact ⟨by rw [completeL, completeR, prologueTrace_public shared, inputTrace_public shared,
    publicationTrace_public shared, traces], encoding⟩

private theorem mappedByte (m : Memory) (a : Addr) (permit : m.canWrite a 1 = true) :
    (m.perm a).isSome = true := by
  cases permission : m.perm a with
  | some _ => rfl
  | none => simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, permission] at permit

private theorem sharedMemoryByte {start : Call} (entry : Entry image start) {machine : RegisterMachine}
    {left right : Memory} (same : SystemRegistersAgree start.machine machine)
    (permL : PermissionsAgree start.memory left) (permR : PermissionsAgree start.memory right)
    (ramL : RAMAgrees left machine) (ramR : RAMAgrees right machine)
    {a : Addr} (permission : Writable start a 1) :
    left.read8 a = right.read8 a := by
  have writeL := (entry.grants.write machine left a 1 same permL permission (.inl rfl)).accessible
  have writeR := (entry.grants.write machine right a 1 same permR permission (.inl rfl)).accessible
  exact Option.some.inj ((ramL a (mappedByte left a writeL)).symm.trans (ramR a (mappedByte right a writeR)))

private theorem encodedBytes_unique {start : Call} (entry : Entry image start) {machine : RegisterMachine}
    {left right : Memory} {a b : ByteArray} (same : SystemRegistersAgree start.machine machine)
    (permL : PermissionsAgree start.memory left) (permR : PermissionsAgree start.memory right)
    (ramL : RAMAgrees left machine) (ramR : RAMAgrees right machine)
    (publishL : left.read64 start.cursor = start.target + BitVec.ofNat 64 a.size)
    (publishR : right.read64 start.cursor = start.target + BitVec.ofNat 64 b.size)
    (sizeL : a.size ≤ start.input.length + start.input.length / 15 + 1)
    (sizeR : b.size ≤ start.input.length + start.input.length / 15 + 1)
    (contentsL : PrefixReadback start left a) (contentsR : PrefixReadback start right b) :
    a = b := by
  have cursorValid := entry.regions start.cursorRegion (by simp)
  have cursorByte (i : Nat) (fits : i < 8) :
      left.read8 (start.cursor + BitVec.ofNat 64 i) = right.read8 (start.cursor + BitVec.ofNat 64 i) :=
    sharedMemoryByte entry same permL permR ramL ramR (.inl (containedAt cursorValid (cursorSpan entry) fits).2)
  have sameCursor : left.read64 start.cursor = right.read64 start.cursor := by
    simp only [Arm64.Memory.read64, cursorByte 0 (by decide), cursorByte 1 (by decide), cursorByte 2 (by decide),
      cursorByte 3 (by decide), cursorByte 4 (by decide), cursorByte 5 (by decide), cursorByte 6 (by decide),
      cursorByte 7 (by decide)]
  have sameByteCount := congrArg BitVec.toNat ((BitVec.add_right_inj start.target).mp
    (publishL.symm.trans (sameCursor.trans publishR)))
  have span := entry.count
  have sameSize : a.size = b.size := by
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.size < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.size < 2 ^ 64)] using sameByteCount
  have allBytes : a.toList = b.toList := by
    apply List.ext_getElem (by simpa only [byteArrayListLength] using sameSize)
    intro i leftFit rightFit
    have selectionL : a.toList[i]? = some a.toList[i] := List.getElem?_eq_some_iff.mpr ⟨leftFit, rfl⟩
    have selectionR : b.toList[i]? = some b.toList[i] := List.getElem?_eq_some_iff.mpr ⟨rightFit, rfl⟩
    have inRange : i < a.size := by rwa [byteArrayListLength] at leftFit
    have limit : i + 1 ≤ start.targetRegion.size := by
      change i + 1 ≤ 3 + start.input.length + start.input.length / 6
      omega
    have permit : start.targetRegion.contains (start.target + BitVec.ofNat 64 i) 1 :=
      containsOffset (entry.regions start.targetRegion (by simp)) limit (by decide)
    have identical := sharedMemoryByte entry same permL permR ramL ramR (.inr (.inr (.inl permit)))
    exact UInt8.toBitVec_inj.mp ((contentsL i _ selectionL).symm.trans (identical.trans (contentsR i _ selectionR)))
  rw [EthLib.Base.toList_eq_data_toList, EthLib.Base.toList_eq_data_toList] at allBytes
  exact ByteArray.ext (Array.toList_inj.mp allBytes)

private theorem result_eq_call {start : Call} (entry : Entry image start) {machine : RegisterMachine}
    {cpu : CPU} {memory : Memory} {encoded actual : ByteArray} {trace actualTrace : List Event} {after : Cursor start}
    (result : Result image start machine cpu memory encoded trace)
    (complete : CompletedCall start after actual actualTrace) :
    trace = actualTrace ∧ encoded = actual := by
  obtain ⟨ran, returned, regs, ram, system, permits, _, _, published, _, tight, contents, _, _, _, _⟩ := result
  have leftDone : ReturnsOutside start.code machine := ⟨_, regs.pc, returned.symm ▸ entry.linkOutside⟩
  have rightDone : ReturnsOutside start.code after.machine :=
    ⟨_, after.registers.pc, complete.returned.symm ▸ entry.linkOutside⟩
  obtain ⟨sameTrace, sameMachine⟩ := completedPathUnique (entry.regions (image.region start.code) (by simp))
    ran complete.ran leftDone rightDone
  subst machine
  exact ⟨sameTrace, encodedBytes_unique entry system permits after.permissions ram after.ram
    published complete.published tight complete.tight contents complete.contents⟩

/-- Exact linked raw encoder behavior, including public independence of
the complete access trace and encoded bytes for arbitrary admitted calls. -/
theorem verified : Verified image := by
  refine ⟨executes, ?_⟩
  intro left right le re shared m n cpu₁ cpu₂ mem₁ mem₂ bytes₁ bytes₂ trace₁ trace₂ result₁ result₂
  obtain ⟨afterL, checkedL, actionsL, leftCall⟩ := compressBlockCall le
  obtain ⟨afterR, checkedR, actionsR, rightCall⟩ := compressBlockCall re
  obtain ⟨traceL, encodingL⟩ := result_eq_call le result₁ leftCall
  obtain ⟨traceR, encodingR⟩ := result_eq_call re result₂ rightCall
  obtain ⟨traces, encodings⟩ := leftCall.publicAgreement le re shared rightCall
  exact ⟨traceL.trans (traces.trans traceR.symm), encodingL.trans (encodings.trans encodingR.symm)⟩

end Snappy.CompressBlock.RISCV64
