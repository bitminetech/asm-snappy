import SnappyProofs.FrameCompress.ARM64Schedule
import SnappyProofs.FrameCompress.ARM64BlockArguments
import SnappyProofs.FrameCompress.EthLibPreamble
import SnappyProofs.FrameCompress.ARM64ScratchGate

namespace Snappy.FrameCompress.ARM64

open Arm64

/-- The length prefix starts in the scratch output region immediately after the hash table. -/
theorem replay_varint_setup_observed {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 196#64) :
    ∃ next, LocalPath base 2 (Schedule.control base [196, 200]) s next ∧ next.pc = base + 204#64 ∧
      next.readReg64 .x11 = s.readReg64 .x26 ∧ next.readReg64 .x12 = s.readReg64 .x25 ∧
      next.mem = s.mem ∧ next.sp = s.sp ∧ next.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 11#5 → i ≠ 12#5 → next.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let a := assign s .x11 (s.readReg64 .x26)
  let b := assign a .x12 (s.readReg64 .x25)
  have pcA : a.pc = base + 200#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have first := LocalPath.one ⟨49, by decide⟩ pc (by decide +kernel) image running (evalMove base s .x11 .x26)
  have second := LocalPath.one (after := b) ⟨50, by decide⟩ pcA (by decide +kernel) image running
    (show (program base).evalInst (.logicalShift .W64 .ORR .x12 .xzr .x25 .LSL 0) a = b by
      rw [evalMove, assignOther s _ (by decide)])
  refine ⟨b, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · simpa [Schedule.control, Schedule.fetch, instructionAccess,
      Snappy.UncompressBlock.ARM64.instructionAccess, pc, pcA] using first.append second
  · rw [assignPC, pcA, BitVec.add_assoc]; rfl
  · rw [show b.readReg64 .x11 = a.readReg64 .x11 from assignOther a _ (by decide)]
    simp [a, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]
  · simp [b, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]
  · intro i newStream count
    exact (assignOther a _ count).trans (assignOther s _ newStream)

def varintGroup (remaining : Addr) : UInt8 :=
  UInt8.ofNat (if remaining.toNat < 128 then remaining else remaining ||| 128#64).toNat

theorem varintGroup_natural (remaining : Addr) :
    varintGroup remaining = UInt8.ofNat
      (if remaining.toNat < 128 then remaining.toNat else remaining.toNat % 128 + 128) := by
  by_cases last : remaining.toNat < 128
  · simp [varintGroup, last]
  · simp only [varintGroup, last, ite_false]
    have digit : BitVec.ofNat 8 (remaining.toNat % 128 + 128) =
        (remaining.setWidth 7).zeroExtend 8 + 128#8 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth]
    have append : (1#1) ++ (remaining.setWidth 7) =
        (remaining.setWidth 7).zeroExtend 8 + 128#8 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_add]
      change 128 + (remaining.setWidth 7).toNat =
        (((remaining.setWidth 7).setWidth 8).toNat + 128) % 256
      have low := (remaining.setWidth 7).isLt
      have widened : ((remaining.setWidth 7).setWidth 8).toNat = (remaining.setWidth 7).toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : (remaining.setWidth 7).toNat < 2 ^ 8)]
      rw [widened]
      omega
    have taken : (remaining ||| 128#64).setWidth 8 =
        (remaining.setWidth 7).zeroExtend 8 + 128#8 := by
      rw [← append]
      apply BitVec.eq_of_getLsbD_eq
      intro j fits
      have choices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or]
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp <;> first | rfl | (cases remaining.getLsbD _ <;> rfl)
    apply UInt8.toBitVec_inj.mp
    change BitVec.ofNat 8 (remaining ||| 128#64).toNat = BitVec.ofNat 8 _
    rw [digit]
    exact taken

theorem replay_varint_decision_observed {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 204#64) :
    ∃ finish, LocalPath base 2 (Schedule.control base [204, 208]) s finish ∧
      finish.pc = (if (s.readReg64 .x12).toNat < 128 then base + 228#64 else base + 212#64) ∧
      finish.mem = s.mem ∧ finish.regs = s.regs ∧ finish.sp = s.sp ∧ finish.status = s.status := by
  let a := compare s .xzr .x12 128#64
  let finish := a.setPC (if (s.readReg64 .x12).toNat < 128 then base + 228#64 else base + 212#64)
  have branch : a.pc = base + 208#64 := by
    simp [a, compare, State.writeReg64, State.setPState, State.advancePC, pc, BitVec.add_assoc]
  have eval : (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x12 128 false) s = a := by
    simp [Program.evalInst, execInstWithSvc, execAddSubImm, a, compare, evalAddSub, State.readReg, State.writeReg]
  have first := LocalPath.one ⟨51, by decide⟩ pc (by decide +kernel) image running eval
  have second : LocalPath base 1 _ a finish := LocalPath.one ⟨52, by decide⟩ branch
    (by decide +kernel) image running (branchBelow base s .x12 .xzr 128#64 208#64 20#64 228#64 212#64 branch rfl rfl)
  refine ⟨finish, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simpa [Schedule.control, Schedule.fetch, instructionAccess,
    Snappy.UncompressBlock.ARM64.instructionAccess, pc, branch] using first.append second

private def storeGroup (s : State) (r : Reg) : State :=
  let address := s.readReg64 .x11
  assign (s.setMem (s.mem.writeSized .B8 address (s.readReg64 r))) .x11 (address + 1#64)

private theorem evalStoreGroup (base : Addr) (s : State) (r : Reg)
    (writable : s.mem.canWrite (s.readReg64 .x11) 1 = true) :
    (program base).evalInst (.str .B8 r (.PostIndex .x11 1#64)) s = storeGroup s r := by
  change s.mem.canWrite (s.regs.regs 11#5) 1 = true at writable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg64, State.setMem, State.advancePC,
    RegFile.read, RegFile.write, MemWidth.bytes, writable, storeGroup, assign]

theorem replay_varint_last_observed {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 228#64)
    (writable : s.mem.canWrite (s.readReg64 .x11) 1 = true) :
    ∃ finish, LocalPath base 1 (Schedule.varintLast base (s.readReg64 .x11)) s finish ∧ finish.pc = base + 232#64 ∧
      finish.readReg64 .x11 = s.readReg64 .x11 + 1#64 ∧
      finish.mem = s.mem.writeSized .B8 (s.readReg64 .x11) (s.readReg64 .x12) ∧
      finish.sp = s.sp ∧ finish.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 11#5 → finish.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let finish := storeGroup s .x12
  have path := LocalPath.one ⟨57, by decide⟩ pc (by decide +kernel) image running (evalStoreGroup base s .x12 writable)
  refine ⟨finish, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · simpa [Schedule.varintLast, Schedule.fetch, Schedule.write, instructionAccess,
      Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, pc] using path
  · simp [finish, storeGroup, assignPC, State.setMem, pc, BitVec.add_assoc]
  · simp [finish, storeGroup, assign, State.setMem, State.advancePC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  · intro i other
    exact assignOther (s.setMem (s.mem.writeSized .B8 (s.readReg64 .x11) (s.readReg64 .x12))) _ other

theorem replay_varint_more_observed {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 212#64)
    (writable : s.mem.canWrite (s.readReg64 .x11) 1 = true)
    (afterWrite : Loaded base (s.mem.writeSized .B8 (s.readReg64 .x11) (s.readReg64 .x12 ||| 128#64))) :
    ∃ finish, LocalPath base 4 (Schedule.varintMore base (s.readReg64 .x11)) s finish ∧ finish.pc = base + 204#64 ∧
      finish.readReg64 .x11 = s.readReg64 .x11 + 1#64 ∧
      finish.readReg64 .x12 = s.readReg64 .x12 >>> 7 ∧
      finish.mem = s.mem.writeSized .B8 (s.readReg64 .x11) (s.readReg64 .x12 ||| 128#64) ∧
      finish.sp = s.sp ∧ finish.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 →
        finish.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let value := s.readReg64 .x12 ||| 128#64
  let a := assign s .x13 value
  let b := storeGroup a .x13
  let c := assign b .x12 (s.readReg64 .x12 >>> 7)
  let finish := c.setPC (base + 204#64)
  have pcA : a.pc = base + 216#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have pcB : b.pc = base + 220#64 := by simp [b, storeGroup, assignPC, State.setMem, pcA, BitVec.add_assoc]
  have pcC : c.pc = base + 224#64 := by rw [assignPC, pcB, BitVec.add_assoc]; rfl
  have writes : b.mem = s.mem.writeSized .B8 (s.readReg64 .x11) value := by
    simp [b, storeGroup, a, assign, State.setMem, State.advancePC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  have shifts : b.readReg64 .x12 = s.readReg64 .x12 := by
    simp [b, storeGroup, a, assign, State.setMem, State.advancePC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  have first := LocalPath.one ⟨53, by decide⟩ pc (by decide +kernel) image running
    (show (program base).evalInst (.logicalImm .W64 .ORR .x13 .x12 128#64) s = a by
      simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg,
        a, assign, value])
  have canWrite : a.mem.canWrite (a.readReg64 .x11) 1 = true := by
    change s.mem.canWrite ((assign s (.gpr 13) value).readReg64 (.gpr 11)) 1 = true
    rw [assignOther s value (by decide)]
    exact writable
  have second := LocalPath.one ⟨54, by decide⟩ pcA (by decide +kernel) image running
    (evalStoreGroup base a .x13 canWrite)
  have third := LocalPath.one ⟨55, by decide⟩ pcB (by decide +kernel) (writes ▸ afterWrite) running
    (show (program base).evalInst (.bitfield .W64 .UBFM .x12 .x12 7 63) b = c by
      have field (old count : Addr) : evalBitfield .W64 .UBFM old count 7 63 = count >>> 7 := rfl
      simp [Program.evalInst, execInstWithSvc, execBitfield, field, assign, State.readReg, State.writeReg, c, shifts])
  have fourth := LocalPath.one ⟨56, by decide⟩ pcC (by decide +kernel) (writes ▸ afterWrite) running
    (show (program base).evalInst (.b (-20)) c = finish by
      simp [Program.evalInst, execInstWithSvc, finish, pcC, BitVec.add_assoc])
  refine ⟨finish, ?_, rfl, ?_, ?_, writes, rfl, rfl, ?_⟩
  · have fixed : a.readReg64 .x11 = s.readReg64 .x11 := assignOther s value (by decide)
    simpa [Schedule.varintMore, Schedule.fetch, Schedule.write, instructionAccess,
      Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, pc, pcA, pcB, pcC, fixed] using
      ((first.append second).append third).append fourth
  · simp [finish, c, b, a, assign, storeGroup, State.setPC, State.setMem, State.advancePC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · simp [finish, c, assign, State.setPC, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · intro i cursor count tag
    rw [show finish.readReg64 (.gpr i) = c.readReg64 (.gpr i) from rfl,
      show c.readReg64 (.gpr i) = b.readReg64 (.gpr i) from assignOther b _ count,
      show b.readReg64 (.gpr i) = a.readReg64 (.gpr i) from
        assignOther (a.setMem (a.mem.writeSized .B8 (a.readReg64 .x11) (a.readReg64 .x13))) _ cursor]
    exact assignOther s _ tag

theorem replay_cursor_slot_observed {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 232#64) (aligned : s.spAligned = true)
    (writable : s.mem.canWrite (blockCursorSlot s) 8 = true) :
    ∃ finish, LocalPath base 1 ([Schedule.fetch base 232, Schedule.write (blockCursorSlot s) 8]) s finish ∧ finish.pc = base + 236#64 ∧
      finish.mem = s.mem.write64 (blockCursorSlot s) (s.readReg64 .x11) ∧
      finish.sp = s.sp ∧ finish.status = s.status ∧ finish.regs = s.regs := by
  let finish := (s.setMem (s.mem.write64 (blockCursorSlot s) (s.readReg64 .x11))).advancePC
  have stored : (program base).evalInst (.str .X64 .x11 (.Offset .sp 120#64)) s = finish := by
    simp [Program.evalInst, execInstWithSvc, evalAddrMode, AddrMode.baseReg, checkAddrSPAligned,
      checkRegSPAligned, finish, blockCursorSlot, aligned, Memory.writeSized, MemWidth.bytes,
      State.readReg64, show s.mem.canWrite (s.sp + 120#64) 8 = true from writable]
  have path := LocalPath.one ⟨58, by decide⟩ pc (by decide +kernel) image running stored
  refine ⟨finish, ?_, by simp [finish, State.setMem, State.advancePC, pc, BitVec.add_assoc], rfl, rfl, rfl, rfl⟩
  simpa [Schedule.fetch, Schedule.write, instructionAccess, Snappy.UncompressBlock.ARM64.instructionAccess,
    evalAddrMode, pc, blockCursorSlot, State.readReg64] using path

theorem replay_varint_decision {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 204#64) :
    ∃ finish trace, LocalPath base 2 trace s finish ∧
      finish.pc = (if (s.readReg64 .x12).toNat < 128 then base + 228#64 else base + 212#64) ∧
      finish.mem = s.mem ∧ finish.regs = s.regs ∧ finish.sp = s.sp ∧ finish.status = s.status := by
  obtain ⟨finish, path, atEnd, mem, regs, sp, live⟩ := replay_varint_decision_observed image running pc
  exact ⟨finish, _, path, atEnd, mem, regs, sp, live⟩

theorem replay_varint_last {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 228#64)
    (writable : s.mem.canWrite (s.readReg64 .x11) 1 = true) :
    ∃ finish trace, LocalPath base 1 trace s finish ∧ finish.pc = base + 232#64 ∧
      finish.readReg64 .x11 = s.readReg64 .x11 + 1#64 ∧
      finish.mem = s.mem.writeSized .B8 (s.readReg64 .x11) (s.readReg64 .x12) ∧
      finish.sp = s.sp ∧ finish.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 11#5 → finish.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨finish, path, atEnd, cursor, mem, sp, live, regs⟩ := replay_varint_last_observed image running pc writable
  exact ⟨finish, _, path, atEnd, cursor, mem, sp, live, regs⟩

theorem replay_varint_more {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 212#64)
    (writable : s.mem.canWrite (s.readReg64 .x11) 1 = true)
    (afterWrite : Loaded base (s.mem.writeSized .B8 (s.readReg64 .x11) (s.readReg64 .x12 ||| 128#64))) :
    ∃ finish trace, LocalPath base 4 trace s finish ∧ finish.pc = base + 204#64 ∧
      finish.readReg64 .x11 = s.readReg64 .x11 + 1#64 ∧
      finish.readReg64 .x12 = s.readReg64 .x12 >>> 7 ∧
      finish.mem = s.mem.writeSized .B8 (s.readReg64 .x11) (s.readReg64 .x12 ||| 128#64) ∧
      finish.sp = s.sp ∧ finish.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 →
        finish.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨finish, path, atEnd, cursor, count, mem, sp, live, regs⟩ := replay_varint_more_observed image running pc writable afterWrite
  exact ⟨finish, _, path, atEnd, cursor, count, mem, sp, live, regs⟩

theorem replay_varint_setup {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 196#64) :
    ∃ next trace, LocalPath base 2 trace s next ∧ next.pc = base + 204#64 ∧
      next.readReg64 .x11 = s.readReg64 .x26 ∧ next.readReg64 .x12 = s.readReg64 .x25 ∧
      next.mem = s.mem ∧ next.sp = s.sp ∧ next.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 11#5 → i ≠ 12#5 → next.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨next, path, finish, cursor, count, mem, sp, live, regs⟩ := replay_varint_setup_observed image running pc
  exact ⟨next, _, path, finish, cursor, count, mem, sp, live, regs⟩

theorem replay_cursor_slot {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 232#64) (aligned : s.spAligned = true)
    (writable : s.mem.canWrite (blockCursorSlot s) 8 = true) :
    ∃ finish trace, LocalPath base 1 trace s finish ∧ finish.pc = base + 236#64 ∧
      finish.mem = s.mem.write64 (blockCursorSlot s) (s.readReg64 .x11) ∧
      finish.sp = s.sp ∧ finish.status = s.status ∧ finish.regs = s.regs := by
  obtain ⟨finish, path, stop, mem, sp, live, regs⟩ := replay_cursor_slot_observed image running pc aligned writable
  exact ⟨finish, _, path, stop, mem, sp, live, regs⟩

end Snappy.FrameCompress.ARM64
