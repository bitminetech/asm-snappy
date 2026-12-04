import SnappyProofs.FrameUncompress.ARM64RawSchedule

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access StoresAt)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private theorem CopyProgress.setPC {initial s : State} {done : Nat}
    (work : CopyProgress initial s done) (pc : Addr) : CopyProgress initial (s.setPC pc) done :=
  ⟨work.source, work.destination, work.remaining, work.output, work.outside, work.readable, work.permissions,
    work.registers, work.sp, work.status, work.vectors⟩

private theorem CopyProgress.wideCheck {initial s : State} {done : Nat}
    (work : CopyProgress initial s done) (base : Addr) : CopyProgress initial (wideCheck base s) done :=
  ⟨work.source, work.destination, work.remaining, work.output, work.outside, work.readable, work.permissions,
    work.registers, work.sp, work.status, work.vectors⟩

private theorem storesInCycle {initial s : State} {done : Nat} {rows : List Row}
    {wide : Bool} (progress : CopyProgress initial s done)
    (event : (storeSite wide, fetchedTransfer wide s) ∈ rows)
    {i : Nat} (fits : i < transferBytes wide) :
    StoresAt (NativeTrace rows) (copyDestination initial (done + i)) := by
  let operation : Access := ⟨.write, s.readReg64 .x9, transferBytes wide⟩
  have selected : operation ∈ nativeRow (storeSite wide, fetchedTransfer wide s) := by
    have found := (transferDecode wide).2
    cases wide <;>
      simp [operation, nativeRow, found, nativeAccess, Snappy.UncompressBlock.ARM64.instructionAccess,
        transferStore, transferSize, transferBytes, fetchedTransfer, evalAddrMode, State.readReg64,
        State.advancePC, State.writeReg64, RegFile.read, RegFile.write, MemWidth.bytes]
  refine ⟨operation, List.mem_flatMap.mpr ⟨_, event, selected⟩, rfl, i, fits, ?_⟩
  rw [show operation.base = s.readReg64 .x9 from rfl, progress.destination, copyDestination, copyDestination,
    BitVec.ofNat_add, BitVec.add_assoc]

private theorem storesJoinLeft {rows tail : List Row} {a : Addr}
    (record : StoresAt (NativeTrace rows) a) : StoresAt (NativeTrace (rows ++ tail)) a := by
  obtain ⟨operation, there, span⟩ := record
  exact ⟨operation, by simp only [NativeTrace, List.flatMap_append]; exact List.mem_append_left _ there, span⟩

private theorem storesJoinRight {rows tail : List Row} {a : Addr}
    (record : StoresAt (NativeTrace tail) a) : StoresAt (NativeTrace (rows ++ tail)) a := by
  obtain ⟨operation, there, span⟩ := record
  exact ⟨operation, by simp only [NativeTrace, List.flatMap_append]; exact List.mem_append_right _ there, span⟩

private theorem copyTail {base : Addr} {initial : State} (entry : CopyGrants base initial)
    (running : initial.status = .Running) (remaining : Nat) {current : State} {done : Nat}
    (work : CopyProgress initial current done) (length : copyLength current = remaining)
    (image : Loaded base current.mem) (pc : current.pc = base + 260#64) :
    ∃ final rows, WrapperSteps base rows current final ∧ rows.length ≤ 5 * remaining + 1 ∧
      final.pc = base + 280#64 ∧ Loaded base final.mem ∧ CopyProgress initial final (copyLength initial) ∧
      (∀ i, done ≤ i → i < copyLength initial → StoresAt (NativeTrace rows) (copyDestination initial i)) ∧
      NativeTrace rows = rawTailTrace base (initial.readReg64 .x12) (initial.readReg64 .x9) done remaining := by
  induction remaining using Nat.strongRecOn generalizing current done with
  | ind remaining ih =>
    let tested := byteCheck base current
    have test := checkByte image (work.status.trans running) pc
    have testTrace : NativeTrace [(⟨65, by decide⟩, current)] = sequentialFetch base [65] := by
      apply checkedSitesTrace test
      intro row present
      obtain rfl := List.mem_singleton.mp present
      change (decoded ⟨65, by decide⟩).any noData = true
      decide +kernel
    have checked : CopyProgress initial tested done := work.setPC _
    have left := work.remaining
    have count : (tested.readReg64 .x14).toNat = remaining := length
    by_cases empty : remaining = 0
    · have zero : current.readReg64 .x14 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        exact length.trans empty
      have finished : done = copyLength initial := by omega
      have atExit : tested.pc = base + 280#64 := by simp [tested, byteCheck, zero, State.setPC]
      exact ⟨tested, _, test, by simp, atExit, image, finished ▸ checked,
        by intro i progress len; omega, by simpa only [empty, rawTailTrace] using testTrace⟩
    · have nonzero : current.readReg64 .x14 ≠ 0#64 := by
        intro zero
        have size := congrArg BitVec.toNat zero
        exact empty (length.symm.trans size)
      have atMove : tested.pc = base + 264#64 := by simp [tested, byteCheck, nonzero, State.setPC]
      have fits : transferBytes false ≤ copyLength tested := by
        change 1 ≤ (tested.readReg64 .x14).toNat
        omega
      obtain ⟨readable, writable, apart⟩ := copyAccess entry checked false fits
      obtain ⟨moved, keptImage⟩ := oneCopyCycle (s := tested) false image (checked.status.trans running)
        atMove readable writable apart
      have writeEvent : (storeSite false, fetchedTransfer false tested) ∈ copyCycleRows false tested := by simp [copyCycleRows]
      have movedLength : (copyCycleRows false tested).length = 4 := rfl
      let next := copiedOnce base false tested
      have nextWork : CopyProgress initial next (done + 1) := copiedProgress entry checked false fits
      have nextRemaining := nextWork.remaining
      have size : copyLength next = remaining - 1 := by omega
      obtain ⟨final, rest, replay, bound, endPC, finalImage, finished, written, scheduled⟩ :=
        ih (remaining - 1) (by omega) nextWork size keptImage (by rfl)
      refine ⟨final, _, (test.append moved).append replay, ?_, endPC, finalImage, finished, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, movedLength]
        omega
      · intro i prior inside
        by_cases later : done + 1 ≤ i
        · exact storesJoinRight (written i later inside)
        · have eq : i = done + 0 := by omega
          rw [eq]
          exact storesJoinLeft (storesJoinRight (storesInCycle (wide := false) checked writeEvent (by decide : 0 < transferBytes false)))
      · rw [nativeTraceAppend, nativeTraceAppend, testTrace, rawTransferTraceActual moved, scheduled,
          checked.source, checked.destination, List.append_assoc]
        conv =>
          rhs
          rw [show remaining = (remaining - 1) + 1 by omega, rawTailTrace]
        try rfl

private theorem copyWide {base : Addr} {initial : State} (entry : CopyGrants base initial)
    (running : initial.status = .Running) (remaining : Nat) {current : State} {done : Nat}
    (work : CopyProgress initial current done) (length : copyLength current = remaining)
    (image : Loaded base current.mem) (pc : current.pc = base + 236#64) :
    ∃ final rows, WrapperSteps base rows current final ∧ rows.length ≤ 6 * remaining + 3 ∧
      final.pc = base + 280#64 ∧ Loaded base final.mem ∧ CopyProgress initial final (copyLength initial) ∧
      (∀ i, done ≤ i → i < copyLength initial → StoresAt (NativeTrace rows) (copyDestination initial i)) ∧
      NativeTrace rows = rawWideTrace base (initial.readReg64 .x12) (initial.readReg64 .x9) done remaining := by
  induction remaining using Nat.strongRecOn generalizing current done with
  | ind remaining ih =>
    let tested := wideCheck base current
    have guarded := checkWide image (work.status.trans running) pc
    have guardLength : (wideCheckRows current).length = 2 := rfl
    have checked : CopyProgress initial tested done := work.wideCheck base
    have left := work.remaining
    have count : (current.readReg64 .x14).toNat = remaining := length
    by_cases short : remaining < 8
    · have atTail : tested.pc = base + 260#64 := by simp [tested, wideCheck, count, short, State.setPC]
      obtain ⟨final, tail, path, bound, endPC, finalImage, finished, written, scheduled⟩ :=
        copyTail entry running remaining checked length image atTail
      refine ⟨final, _, guarded.append path, ?_, endPC, finalImage, finished, ?_, ?_⟩
      · simp only [List.length_append, guardLength]
        omega
      · intro i lo hi
        exact storesJoinRight (written i lo hi)
      · rw [nativeTraceAppend, rawCheckWideTrace guarded, scheduled]
        rw [rawWideTrace, ite_eq_left short]
    · have atMove : tested.pc = base + 244#64 := by simp [tested, wideCheck, count, short, State.setPC]
      have fits : transferBytes true ≤ copyLength tested := by
        change 8 ≤ (current.readReg64 .x14).toNat
        omega
      obtain ⟨readable, writable, apart⟩ := copyAccess entry checked true fits
      obtain ⟨moved, keptImage⟩ := oneCopyCycle (s := tested) true image (checked.status.trans running)
        atMove readable writable apart
      have writeEvent : (storeSite true, fetchedTransfer true tested) ∈ copyCycleRows true tested := by simp [copyCycleRows]
      have movedLength : (copyCycleRows true tested).length = 4 := rfl
      let next := copiedOnce base true tested
      have nextWork : CopyProgress initial next (done + 8) := copiedProgress entry checked true fits
      have nextRemaining := nextWork.remaining
      have size : copyLength next = remaining - 8 := by omega
      obtain ⟨final, rest, replay, bound, endPC, finalImage, finished, written, scheduled⟩ :=
        ih (remaining - 8) (by omega) nextWork size keptImage (by rfl)
      refine ⟨final, _, (guarded.append moved).append replay, ?_, endPC, finalImage, finished, ?_, ?_⟩
      · simp only [List.length_append, guardLength, movedLength]
        omega
      · intro i prior inside
        by_cases later : done + 8 ≤ i
        · exact storesJoinRight (written i later inside)
        · have eq : i = done + (i - done) := by omega
          have lane : i - done < transferBytes true := by change i - done < 8; omega
          have proof := storesInCycle (wide := true) checked writeEvent lane
          rw [← eq] at proof
          exact storesJoinLeft (storesJoinRight proof)
      · rw [nativeTraceAppend, nativeTraceAppend, rawCheckWideTrace guarded, rawTransferTraceActual moved,
          scheduled, checked.source, checked.destination, List.append_assoc]
        conv =>
          rhs
          rw [rawWideTrace, ite_eq_right short]
        try rfl

/-- Replay the entire raw chunk copy, including the transfer bounds and the jump
into the shared checksum path. Every published byte comes from the input. -/
theorem copyRawChunk {base : Addr} {s : State} (entry : CopyGrants base s)
    (running : s.status = .Running) (image : Loaded base s.mem) (pc : s.pc = base + 236#64) :
    ∃ final rows, WrapperSteps base rows s final ∧ rows.length ≤ 6 * copyLength s + 4 ∧
      final.pc = base + 368#64 ∧ Loaded base final.mem ∧ CopyProgress s final (copyLength s) ∧
      (∀ i < copyLength s, StoresAt (NativeTrace rows) (copyDestination s i)) ∧
      NativeTrace rows = rawWideTrace base (s.readReg64 .x12) (s.readReg64 .x9) 0 (copyLength s) ++
        sequentialFetch base [70] := by
  obtain ⟨done, rows, actual, bound, endPC, preserved, bytes, written, scheduled⟩ :=
    copyWide entry running (copyLength s) (CopyProgress.initial s) rfl image pc
  have jump := leaveCopy preserved (bytes.status.trans running) endPC
  refine ⟨_, _, actual.append jump, ?_, rfl, preserved, bytes.setPC _, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    omega
  · intro i within
    exact storesJoinLeft (written i (Nat.zero_le _) within)
  · rw [nativeTraceAppend, scheduled]
    have trace := checkedSitesTrace jump (by
      intro row inJump
      obtain rfl := List.mem_singleton.mp inJump
      change (decoded ⟨70, by decide⟩).any noData = true
      decide +kernel)
    rw [trace] <;> rfl

end Snappy.FrameUncompress.ARM64
