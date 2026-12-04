import SnappyProofs.FrameCompress.ARM64Representation

namespace Snappy.FrameCompress.ARM64

open Arm64

def chunkHeaderWord (raw : Bool) (length : Addr) : Addr :=
  ((length + 4#64) <<< 8) ||| if raw then 1#64 else 0#64

private def shiftHeader (s : State) : State := assign s .x10 (s.readReg64 .x10 <<< 8)

private theorem evalShiftHeader (base : Addr) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM .x10 .x10 56 55) s = shiftHeader s := by
  have field (old value : Addr) : evalBitfield .W64 .UBFM old value 56 55 = value <<< 8 := rfl
  simp [Program.evalInst, execInstWithSvc, execBitfield, field, shiftHeader, assign, State.readReg, State.writeReg]

private theorem value10 (s : State) (value : Addr) : (assign s .x10 value).readReg64 .x10 = value := by
  simp [assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]

theorem replay_compressed_header_word_observed {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 276#64) :
    ∃ next, LocalPath base 2 (Schedule.tag base false) s next ∧ next.pc = base + 284#64 ∧
      next.readReg64 .x10 = chunkHeaderWord false (s.readReg64 .x9) ∧ next.mem = s.mem ∧
      next.status = s.status ∧ next.sp = s.sp ∧
      (∀ i : BitVec 5, i ≠ 10#5 → next.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let a := assign s .x10 (s.readReg64 .x9 + 4#64)
  let next := shiftHeader a
  have atShift : a.pc = base + 280#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have first := LocalPath.one ⟨69, by decide⟩ pc (by decide +kernel) image running (evalAddImmediate base s .x10 .x9 4)
  have second := LocalPath.one ⟨70, by decide⟩ atShift (by decide +kernel) image running (evalShiftHeader base a)
  refine ⟨next, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · simpa [Schedule.tag, Schedule.control, Schedule.fetch, instructionAccess,
      Snappy.UncompressBlock.ARM64.instructionAccess, pc, atShift] using first.append second
  · change (assign a .x10 _).pc = _
    rw [assignPC, atShift, BitVec.add_assoc]
    rfl
  · change (assign a .x10 (a.readReg64 .x10 <<< 8)).readReg64 .x10 = _
    simp [value10, a, chunkHeaderWord]
  · intro i other
    exact (assignOther a _ other).trans (assignOther s _ other)

theorem replay_raw_header_word_observed {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 344#64) :
    ∃ next, LocalPath base 3 (Schedule.tag base true) s next ∧ next.pc = base + 356#64 ∧
      next.readReg64 .x10 = chunkHeaderWord true (s.readReg64 .x25) ∧ next.mem = s.mem ∧
      next.status = s.status ∧ next.sp = s.sp ∧
      (∀ i : BitVec 5, i ≠ 10#5 → next.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let a := assign s .x10 (s.readReg64 .x25 + 4#64)
  let b := shiftHeader a
  let next := assign b .x10 (b.readReg64 .x10 ||| 1#64)
  have atShift : a.pc = base + 348#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have tagPC : b.pc = base + 352#64 := by
    change (assign a .x10 _).pc = _
    rw [assignPC, atShift, BitVec.add_assoc]
    rfl
  have first := LocalPath.one ⟨86, by decide⟩ pc (by decide +kernel) image running (evalAddImmediate base s .x10 .x25 4)
  have second := LocalPath.one ⟨87, by decide⟩ atShift (by decide +kernel) image running (evalShiftHeader base a)
  have third := LocalPath.one ⟨88, by decide⟩ tagPC (by decide +kernel) image running
    (show (program base).evalInst (.logicalImm .W64 .ORR .x10 .x10 1#64) b = next by
      simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg,
        next, assign])
  refine ⟨next, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · simpa [Schedule.tag, Schedule.control, Schedule.fetch, instructionAccess,
      Snappy.UncompressBlock.ARM64.instructionAccess, pc, atShift, tagPC] using (first.append second).append third
  · rw [assignPC, tagPC, BitVec.add_assoc]
    rfl
  · simp [next, a, b, shiftHeader, value10, chunkHeaderWord]
  · intro i other
    exact (assignOther b _ other).trans ((assignOther a _ other).trans (assignOther s _ other))

private def pushWord (s : State) (r : Reg) : State :=
  let address := s.readReg64 .x24
  assign (s.setMem (s.mem.writeSized .W32 address (s.readReg64 r))) .x24 (address + 4#64)

private theorem pushWordAt (base : Addr) (s : State) (r : Reg)
    (writable : s.mem.canWrite (s.readReg64 .x24) 4 = true) :
    (program base).evalInst (.str .W32 r (.PostIndex .x24 4#64)) s = pushWord s r := by
  change s.mem.canWrite (s.regs.regs 24#5) 4 = true at writable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg64, State.setMem, State.advancePC,
    RegFile.read, RegFile.write, MemWidth.bytes, writable, pushWord, assign]

private def firstStore (raw : Bool) : Fin Image.arm64Words.length :=
  if raw then ⟨89, by decide⟩ else ⟨71, by decide⟩

private def secondStore (raw : Bool) : Fin Image.arm64Words.length :=
  if raw then ⟨90, by decide⟩ else ⟨72, by decide⟩

theorem replay_chunk_header_stores_observed {base : Addr} {s : State} (raw : Bool) (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + (if raw then 356#64 else 284#64))
    (firstWrite : s.mem.canWrite (s.readReg64 .x24) 4 = true)
    (firstLoaded : Loaded base (s.mem.writeSized .W32 (s.readReg64 .x24) (s.readReg64 .x10)))
    (secondWrite : (s.mem.writeSized .W32 (s.readReg64 .x24) (s.readReg64 .x10)).canWrite
      (s.readReg64 .x24 + 4#64) 4 = true) :
    ∃ finish, LocalPath base 2 (Schedule.chunkStores base (s.readReg64 .x24) raw) s finish ∧
      finish.pc = base + (if raw then 364#64 else 292#64) ∧
      finish.readReg64 .x24 = s.readReg64 .x24 + 8#64 ∧
      finish.mem = (s.mem.writeSized .W32 (s.readReg64 .x24) (s.readReg64 .x10)).writeSized
        .W32 (s.readReg64 .x24 + 4#64) (s.readReg64 .x11) ∧
      finish.sp = s.sp ∧ finish.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 24#5 → finish.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let a := pushWord s .x10
  let finish := pushWord a .x11
  have begin : s.pc = base + BitVec.ofNat 64 (4 * (firstStore raw).val) := by cases raw <;> exact pc
  have checksumPC : a.pc = base + BitVec.ofNat 64 (4 * (secondStore raw).val) := by
    cases raw <;> simp [a, pushWord, assignPC, State.setMem, pc, secondStore, BitVec.add_assoc]
  have tag : decoded (firstStore raw) = some (.str .W32 .x10 (.PostIndex .x24 4#64)) := by
    cases raw <;> decide +kernel
  have checksum : decoded (secondStore raw) = some (.str .W32 .x11 (.PostIndex .x24 4#64)) := by
    cases raw <;> decide +kernel
  have cursor : a.readReg64 .x24 = s.readReg64 .x24 + 4#64 := by
    simp [a, pushWord, assign, State.writeReg64, State.setMem, State.readReg64, State.advancePC,
      RegFile.read, RegFile.write]
  have finalWrite : a.mem.canWrite (a.readReg64 .x24) 4 = true := by
    rw [cursor]
    exact secondWrite
  have first := LocalPath.one (firstStore raw) begin tag image running (pushWordAt base s .x10 firstWrite)
  have second := LocalPath.one (secondStore raw) checksumPC checksum firstLoaded running (pushWordAt base a .x11 finalWrite)
  refine ⟨finish, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · cases raw <;> simpa [Schedule.chunkStores, Schedule.fetch, Schedule.write, instructionAccess,
      Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, pc, checksumPC, secondStore, cursor] using
      first.append second
  · cases raw <;> simp [finish, pushWord, assignPC, State.setMem, checksumPC, secondStore, BitVec.add_assoc]
  · rw [show finish.readReg64 .x24 = a.readReg64 .x24 + 4#64 by
      simp [finish, pushWord, assign, State.writeReg64, State.setMem, State.readReg64, State.advancePC,
        RegFile.read, RegFile.write], cursor, BitVec.add_assoc]
    rfl
  · have value : a.readReg64 .x11 = s.readReg64 .x11 := by
      simp [a, pushWord, assign, State.writeReg64, State.setMem, State.readReg64, State.advancePC,
        RegFile.read, RegFile.write]
    change (s.mem.writeSized .W32 (s.readReg64 .x24) (s.readReg64 .x10)).writeSized
      .W32 (a.readReg64 .x24) (a.readReg64 .x11) = _
    rw [cursor, value]

  · intro i other
    exact (assignOther (a.setMem (a.mem.writeSized .W32 (a.readReg64 .x24) (a.readReg64 .x11))) _ other).trans
      (assignOther (s.setMem (s.mem.writeSized .W32 (s.readReg64 .x24) (s.readReg64 .x10))) _ other)

theorem replay_compressed_header_word {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 276#64) :
    ∃ next trace, LocalPath base 2 trace s next ∧ next.pc = base + 284#64 ∧
      next.readReg64 .x10 = chunkHeaderWord false (s.readReg64 .x9) ∧ next.mem = s.mem ∧
      next.status = s.status ∧ next.sp = s.sp ∧
      (∀ i : BitVec 5, i ≠ 10#5 → next.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨next, path, pcEnd, value, mem, live, sp, keep⟩ := replay_compressed_header_word_observed image running pc
  exact ⟨next, _, path, pcEnd, value, mem, live, sp, keep⟩

theorem replay_raw_header_word {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 344#64) :
    ∃ next trace, LocalPath base 3 trace s next ∧ next.pc = base + 356#64 ∧
      next.readReg64 .x10 = chunkHeaderWord true (s.readReg64 .x25) ∧ next.mem = s.mem ∧
      next.status = s.status ∧ next.sp = s.sp ∧
      (∀ i : BitVec 5, i ≠ 10#5 → next.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨next, path, pcEnd, value, mem, live, sp, keep⟩ := replay_raw_header_word_observed image running pc
  exact ⟨next, _, path, pcEnd, value, mem, live, sp, keep⟩

theorem replay_chunk_header_stores {base : Addr} {s : State} (raw : Bool) (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + (if raw then 356#64 else 284#64))
    (firstWrite : s.mem.canWrite (s.readReg64 .x24) 4 = true)
    (firstLoaded : Loaded base (s.mem.writeSized .W32 (s.readReg64 .x24) (s.readReg64 .x10)))
    (secondWrite : (s.mem.writeSized .W32 (s.readReg64 .x24) (s.readReg64 .x10)).canWrite
      (s.readReg64 .x24 + 4#64) 4 = true) :
    ∃ finish trace, LocalPath base 2 trace s finish ∧
      finish.pc = base + (if raw then 364#64 else 292#64) ∧
      finish.readReg64 .x24 = s.readReg64 .x24 + 8#64 ∧
      finish.mem = (s.mem.writeSized .W32 (s.readReg64 .x24) (s.readReg64 .x10)).writeSized
        .W32 (s.readReg64 .x24 + 4#64) (s.readReg64 .x11) ∧
      finish.sp = s.sp ∧ finish.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 24#5 → finish.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨finish, path, pcEnd, cursor, mem, sp, live, keep⟩ := replay_chunk_header_stores_observed raw image running pc firstWrite firstLoaded secondWrite
  exact ⟨finish, _, path, pcEnd, cursor, mem, sp, live, keep⟩

end Snappy.FrameCompress.ARM64
