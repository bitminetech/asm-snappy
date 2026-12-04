import SnappyProofs.FrameCompress.ARM64Stack
import SnappyProofs.FrameCompress.ARM64ScratchGate
import SnappyProofs.GetUncompressedLength.ARM64Stack

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64
  (SaveSite saveSites pullPair restore_pair restorePreserved StackReadable restoredState epilogue)

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

private theorem restorePairAt {base : Addr} {s : State} (site : Fin Image.arm64Words.length) (slot : SaveSite)
    (room : slot.offset + 16 ≤ 128) (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site.val)) (aligned : s.spAligned = true)
    (readable : StackReadable s.mem s.sp)
    (instruction : decoded site = some (.ldp .W64 false slot.first slot.second
      (.Offset .sp (BitVec.ofNat 64 slot.offset)))) :
    LocalPath base 1 (Schedule.restorePair base site.val s.sp slot.offset) s (slot.restore s) := by
  have first := readable slot.offset (by omega)
  have second : s.mem.canRead (s.sp + BitVec.ofNat 64 slot.offset + 8#64) 8 = true := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using readable (slot.offset + 8) (by omega)
  have path := LocalPath.one site pc instruction image running
    (restore_pair (program base) s slot.first slot.second _ aligned first second)
  simpa [Schedule.restorePair, Schedule.fetch, Schedule.read, pc, instructionAccess, State.readReg64, SaveSite.restore, pullPair,
    Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode,
    show (RegWidth.W64 == RegWidth.W32) = false from rfl] using path

private theorem restorePairs {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 452#64) (aligned : s.spAligned = true) (readable : StackReadable s.mem s.sp) :
    LocalPath base 5 (Schedule.restorePreserved base s.sp) s (restorePreserved s) := by
  let p0 := saveSites[4]'(by decide)
  let p1 := saveSites[3]'(by decide)
  let p2 := saveSites[2]'(by decide)
  let p3 := saveSites[1]'(by decide)
  let p4 := saveSites[0]'(by decide)
  let s1 := p0.restore s
  let s2 := p1.restore s1
  let s3 := p2.restore s2
  let s4 := p3.restore s3
  have pc1 : s1.pc = base + 456#64 := by simp [s1, SaveSite.restore, pullPair, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have pc2 : s2.pc = base + 460#64 := by simp [s2, SaveSite.restore, pullPair, State.advancePC, State.writeReg64, pc1, BitVec.add_assoc]
  have pc3 : s3.pc = base + 464#64 := by simp [s3, SaveSite.restore, pullPair, State.advancePC, State.writeReg64, pc2, BitVec.add_assoc]
  have pc4 : s4.pc = base + 468#64 := by simp [s4, SaveSite.restore, pullPair, State.advancePC, State.writeReg64, pc3, BitVec.add_assoc]
  have first := restorePairAt (s := s) ⟨113, by decide⟩ p0 (by decide) image running pc aligned readable (by decide +kernel)
  have second := restorePairAt (s := s1) ⟨114, by decide⟩ p1 (by decide) image running pc1 aligned readable (by decide +kernel)
  have third := restorePairAt (s := s2) ⟨115, by decide⟩ p2 (by decide) image running pc2 aligned readable (by decide +kernel)
  have fourth := restorePairAt (s := s3) ⟨116, by decide⟩ p3 (by decide) image running pc3 aligned readable (by decide +kernel)
  have fifth := restorePairAt (s := s4) ⟨117, by decide⟩ p4 (by decide) image running pc4 aligned readable (by decide +kernel)
  exact first.append (second.append (third.append (fourth.append fifth)))

private theorem releaseEffect (base : Addr) (s : State) (aligned : s.spAligned = true)
    (low : s.mem.canRead s.sp 8 = true) (link : s.mem.canRead (s.sp + 8#64) 8 = true) :
    (program base).evalInst (.ldp .W64 false .x29 .lr (.PostIndex .sp 128)) s =
      (pullPair .x29 .lr 0 s).writeReg64 .sp (s.sp + 128#64) := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg64, State.writeReg, State.advancePC, pullPair,
    Memory.readSized, MemWidth.bytes, aligned, low, link]

theorem returnFromFrame_observed {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 452#64) (aligned : s.spAligned = true) (readable : StackReadable s.mem s.sp) :
    LocalPath base 7 (Schedule.epilogue base s.sp) s (epilogue s) := by
  have restored := restorePairs image running pc aligned readable
  let t := restorePreserved s
  have tPC : t.pc = base + 472#64 := by
    simp [t, restorePreserved, saveSites, SaveSite.restore, pullPair, State.advancePC, State.writeReg64,
      pc, BitVec.add_assoc]
  have low : t.mem.canRead t.sp 8 = true := by
    change s.mem.canRead s.sp 8 = true
    simpa using readable 0 (by decide)
  have link : t.mem.canRead (t.sp + 8#64) 8 = true := readable 8 (by decide)
  have release := LocalPath.one (before := t) ⟨118, by decide⟩ tPC (by decide +kernel) image running
    (releaseEffect base t aligned low link)
  have releasedPC : (restoredState s).pc = base + 476#64 := by
    change ((pullPair .x29 .lr 0 t).writeReg64 .sp (t.sp + 128#64)).pc = _
    simp [pullPair, State.advancePC, State.writeReg64, tPC, BitVec.add_assoc]
  have exit := LocalPath.one (before := restoredState s) ⟨119, by decide⟩ releasedPC (by decide +kernel) image running
    (show (program base).evalInst (.ret .lr) (restoredState s) = epilogue s by rfl)
  have released : LocalPath base 1 (Schedule.restorePair base 118 s.sp 0) t (restoredState s) := by
    have frame : t.readReg64 .sp = s.sp := rfl
    simpa [Schedule.restorePair, Schedule.fetch, Schedule.read, tPC, frame, instructionAccess, restoredState, t,
      Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode,
      show (RegWidth.W64 == RegWidth.W32) = false from rfl] using release
  have returned : LocalPath base 1 [Schedule.fetch base 476] (restoredState s) (epilogue s) := by
    simpa [Schedule.fetch, instructionAccess, Snappy.UncompressBlock.ARM64.instructionAccess, releasedPC] using exit
  exact (restored.append released).append returned

theorem returnFromFrame {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 452#64) (aligned : s.spAligned = true) (readable : StackReadable s.mem s.sp) :
    ∃ rows, LocalPath base 7 rows s (epilogue s) := by
  exact ⟨_, returnFromFrame_observed image running pc aligned readable⟩

theorem reject_small_buffer_observed {base : Addr} {s : State}
    (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = smallBufferLabel base) (aligned : s.spAligned = true)
    (readable : StackReadable s.mem s.sp) :
    LocalPath base 8 ([Schedule.fetch base 448] ++ Schedule.epilogue base s.sp) s (epilogue (assign s .x0 1)) ∧
      (epilogue (assign s .x0 1)).readReg64 .x0 = 1 ∧ (epilogue (assign s .x0 1)).mem = s.mem := by
  let failed := assign s .x0 1
  have entry : failed.pc = base + 452#64 := by
    rw [assignPC, pc, smallBufferLabel, BitVec.add_assoc]
    rfl
  have reject := LocalPath.one ⟨112, by decide⟩ pc (by decide +kernel) image running
    (evalMoveZero base s .x0 1 0)
  have restored := returnFromFrame_observed (s := failed) image running entry aligned readable
  have beginning : LocalPath base 1 [Schedule.fetch base 448] s failed := by
    simpa [Schedule.fetch, instructionAccess, Snappy.UncompressBlock.ARM64.instructionAccess, pc, smallBufferLabel, failed] using reject
  have unchanged := Snappy.GetUncompressedLength.ARM64.epilogue_unchanged_fields failed
  refine ⟨beginning.append restored, ?_, unchanged.1⟩
  rw [unchanged.2.2.1]
  simp [failed, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]

theorem reject_small_buffer {base : Addr} {s : State}
    (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = smallBufferLabel base) (aligned : s.spAligned = true)
    (readable : StackReadable s.mem s.sp) :
    ∃ rows, LocalPath base 8 rows s (epilogue (assign s .x0 1)) ∧
      (epilogue (assign s .x0 1)).readReg64 .x0 = 1 ∧ (epilogue (assign s .x0 1)).mem = s.mem := by
  exact ⟨_, reject_small_buffer_observed image running pc aligned readable⟩

end Snappy.FrameCompress.ARM64
