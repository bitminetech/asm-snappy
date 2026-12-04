import SnappyProofs.Compress.ARM64Schedule
import SnappyProofs.GetUncompressedLength.ARM64Stack

namespace Snappy.Compress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (SaveSite StackReadable saveSites restorePreserved
  pullPair restore_pair restoredState epilogue)

def restoreEntry (base : Addr) : Addr := base + 252#64

private theorem restore_at {base : Addr} {s : State} (index : Fin Image.arm64Words.length)
    (slot : SaveSite) (inside : slot.offset + 16 ≤ 128)
    (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (instruction : decoded index = some (.ldp .W64 false slot.first slot.second
      (.Offset .sp (BitVec.ofNat 64 slot.offset))))
    (aligned : s.spAligned = true) (readable : StackReadable s.mem s.sp) :
    ∃ events, WrapperSteps base 1 events s (slot.restore s) ∧
      events = [fetchAt base (4 * index.val), readsAt (s.sp + BitVec.ofNat 64 slot.offset) 8,
        readsAt (s.sp + BitVec.ofNat 64 (slot.offset + 8)) 8] := by
  have first := readable slot.offset (by omega)
  have second : s.mem.canRead (s.sp + BitVec.ofNat 64 slot.offset + 8#64) 8 = true := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using readable (slot.offset + 8) (by omega)
  refine ⟨_, WrapperSteps.oneAs index pc instruction image running
    (restore_pair (program base) s slot.first slot.second _ aligned first second), ?_⟩
  simp [instructionAccess, evalAddrMode, State.readReg64, fetchAt, readsAt, pc,
    show (RegWidth.W64 == RegWidth.W32) = false by decide +kernel, BitVec.add_assoc, ← BitVec.ofNat_add]

set_option maxHeartbeats 4000000 in
private theorem restore_registers {base : Addr} {s : State}
    (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = restoreEntry base) (aligned : s.spAligned = true)
    (readable : StackReadable s.mem s.sp) :
    ∃ events, WrapperSteps base 5 events s (restorePreserved s) ∧
      events = [63, 64, 65, 66, 67].flatMap fun site =>
        [fetchAt base (4 * site), readsAt (s.sp + BitVec.ofNat 64 (16 * (68 - site))) 8,
          readsAt (s.sp + BitVec.ofNat 64 (16 * (68 - site) + 8)) 8] := by
  let p1 := saveSites[4]'(by decide)
  let p2 := saveSites[3]'(by decide)
  let p3 := saveSites[2]'(by decide)
  let p4 := saveSites[1]'(by decide)
  let p5 := saveSites[0]'(by decide)
  let s1 := p1.restore s
  let s2 := p2.restore s1
  let s3 := p3.restore s2
  let s4 := p4.restore s3
  have at1 : s1.pc = base + 256#64 := by simp [s1, SaveSite.restore, pullPair, State.advancePC,
    State.writeReg64, pc, restoreEntry, BitVec.add_assoc]
  have at2 : s2.pc = base + 260#64 := by simp [s2, SaveSite.restore, pullPair, State.advancePC,
    State.writeReg64, at1, BitVec.add_assoc]
  have at3 : s3.pc = base + 264#64 := by simp [s3, SaveSite.restore, pullPair, State.advancePC,
    State.writeReg64, at2, BitVec.add_assoc]
  have at4 : s4.pc = base + 268#64 := by simp [s4, SaveSite.restore, pullPair, State.advancePC,
    State.writeReg64, at3, BitVec.add_assoc]
  obtain ⟨_, step1, trace1⟩ := restore_at ⟨63, by decide⟩ p1 (by decide)
    image running pc (by decide +kernel) aligned readable
  obtain ⟨_, step2, trace2⟩ := restore_at ⟨64, by decide⟩ p2 (by decide)
    (s := s1) image running at1 (by decide +kernel) aligned readable
  obtain ⟨_, step3, trace3⟩ := restore_at ⟨65, by decide⟩ p3 (by decide)
    (s := s2) image running at2 (by decide +kernel) aligned readable
  obtain ⟨_, step4, trace4⟩ := restore_at ⟨66, by decide⟩ p4 (by decide)
    (s := s3) image running at3 (by decide +kernel) aligned readable
  obtain ⟨_, step5, trace5⟩ := restore_at ⟨67, by decide⟩ p5 (by decide)
    (s := s4) image running at4 (by decide +kernel) aligned readable
  refine ⟨_, step1.append (step2.append (step3.append (step4.append step5))), ?_⟩
  rw [trace1, trace2, trace3, trace4, trace5]
  rfl

private theorem restore_frame_value (base : Addr) (s : State)
    (aligned : s.spAligned = true) (first : s.mem.canRead s.sp 8 = true)
    (second : s.mem.canRead (s.sp + 8#64) 8 = true) :
    (program base).evalInst (.ldp .W64 false .x29 .lr (.PostIndex .sp 128)) s =
      (pullPair .x29 .lr 0 s).writeReg64 .sp (s.sp + 128#64) := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg64, State.writeReg, State.advancePC, pullPair,
    Memory.readSized, MemWidth.bytes, aligned, first, second]

set_option maxHeartbeats 4000000 in
theorem replay_epilogue {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = restoreEntry base)
    (aligned : s.spAligned = true) (readable : StackReadable s.mem s.sp) :
    ∃ events, WrapperSteps base 7 events s (epilogue s) ∧ events = stackEpilogue base s.sp := by
  let restored := restorePreserved s
  obtain ⟨_, restores, traceRestore⟩ := restore_registers image running pc aligned readable
  have loadPC : restored.pc = base + 272#64 := by
    simp [restored, restorePreserved, saveSites, SaveSite.restore, pullPair, State.writeReg64,
      State.advancePC, pc, restoreEntry, BitVec.add_assoc]
  have low : s.mem.canRead s.sp 8 = true := by simpa using readable 0 (by decide)
  have high := readable 8 (by decide)
  have pop := WrapperSteps.oneAs ⟨68, by decide⟩ loadPC (by decide +kernel) image running
    (restore_frame_value base restored aligned low high)
  have returnPC : (restoredState s).pc = base + 276#64 := by
    change restored.pc + 4#64 = base + 276#64
    simp [loadPC, BitVec.add_assoc]
  have complete := WrapperSteps.oneAs ⟨69, by decide⟩ returnPC (by decide +kernel) image running
    (show (program base).evalInst (.ret .lr) (restoredState s) = epilogue s from rfl)
  refine ⟨_, restores.append (pop.append complete), ?_⟩
  rw [traceRestore]
  have spRestored : restored.sp = s.sp := rfl
  simp [stackEpilogue, instructionAccess, evalAddrMode, State.readReg64, spRestored,
    fetchAt, readsAt, loadPC, returnPC, show (RegWidth.W64 == RegWidth.W32) = false by decide +kernel]

end Snappy.Compress.ARM64
