import SnappyProofs.FrameUncompress.ARM64Arguments

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (SaveSite saveSites pullPair restore_pair restorePreserved StackReadable)

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

def released (s : State) : State :=
  let restored := restorePreserved s
  (pullPair .x29 .lr 0 restored).writeReg64 .sp (restored.sp + 144#64)

def returned (s : State) : State :=
  let restored := released s
  restored.setPC (restored.readReg64 .lr)

private theorem restorePairAt {base : Addr} {s : State} (site : Site) (slot : SaveSite)
    (room : slot.offset + 16 ≤ 128) (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = address base site) (aligned : s.spAligned = true)
    (readable : StackReadable s.mem s.sp)
    (instruction : decoded site = some (.ldp .W64 false slot.first slot.second
      (.Offset .sp (BitVec.ofNat 64 slot.offset)))) :
    WrapperSteps base [(site, s)] s (slot.restore s) := by
  have first := readable slot.offset (by omega)
  have second : s.mem.canRead (s.sp + BitVec.ofNat 64 slot.offset + 8#64) 8 = true := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using readable (slot.offset + 8) (by omega)
  exact WrapperSteps.one site pc instruction image running
    (restore_pair (program base) s slot.first slot.second _ aligned first second)

def restoreRows (s : State) : List Row :=
  let a := (saveSites[4]'(by decide)).restore s
  let b := (saveSites[3]'(by decide)).restore a
  let c := (saveSites[2]'(by decide)).restore b
  let d := (saveSites[1]'(by decide)).restore c
  [(⟨137, by decide⟩, s), (⟨138, by decide⟩, a), (⟨139, by decide⟩, b), (⟨140, by decide⟩, c), (⟨141, by decide⟩, d)]

def returnRows (s : State) : List Row :=
  restoreRows s ++ [(⟨142, by decide⟩, restorePreserved s), (⟨143, by decide⟩, released s)]

private theorem restorePairs {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 548#64) (aligned : s.spAligned = true) (readable : StackReadable s.mem s.sp) :
    WrapperSteps base (restoreRows s) s (restorePreserved s) := by
  let p0 := saveSites[4]'(by decide)
  let p1 := saveSites[3]'(by decide)
  let p2 := saveSites[2]'(by decide)
  let p3 := saveSites[1]'(by decide)
  let p4 := saveSites[0]'(by decide)
  let s1 := p0.restore s
  let s2 := p1.restore s1
  let s3 := p2.restore s2
  let s4 := p3.restore s3
  have pc1 : s1.pc = base + 552#64 := by simp [s1, SaveSite.restore, pullPair, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have pc2 : s2.pc = base + 556#64 := by simp [s2, SaveSite.restore, pullPair, State.advancePC, State.writeReg64, pc1, BitVec.add_assoc]
  have pc3 : s3.pc = base + 560#64 := by simp [s3, SaveSite.restore, pullPair, State.advancePC, State.writeReg64, pc2, BitVec.add_assoc]
  have pc4 : s4.pc = base + 564#64 := by simp [s4, SaveSite.restore, pullPair, State.advancePC, State.writeReg64, pc3, BitVec.add_assoc]
  have first := restorePairAt (s := s) ⟨137, by decide⟩ p0 (by decide) image running pc aligned readable (by decide +kernel)
  have second := restorePairAt (s := s1) ⟨138, by decide⟩ p1 (by decide) image running pc1 aligned readable (by decide +kernel)
  have third := restorePairAt (s := s2) ⟨139, by decide⟩ p2 (by decide) image running pc2 aligned readable (by decide +kernel)
  have fourth := restorePairAt (s := s3) ⟨140, by decide⟩ p3 (by decide) image running pc3 aligned readable (by decide +kernel)
  have fifth := restorePairAt (s := s4) ⟨141, by decide⟩ p4 (by decide) image running pc4 aligned readable (by decide +kernel)
  exact first.append (second.append (third.append (fourth.append fifth)))

private theorem releaseEffect (base : Addr) (s : State) (aligned : s.spAligned = true)
    (low : s.mem.canRead s.sp 8 = true) (link : s.mem.canRead (s.sp + 8#64) 8 = true) :
    (program base).evalInst (.ldp .W64 false .x29 .lr (.PostIndex .sp 144)) s =
      (pullPair .x29 .lr 0 s).writeReg64 .sp (s.sp + 144#64) := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg64, State.writeReg, State.advancePC, pullPair,
    Memory.readSized, MemWidth.bytes, aligned, low, link]

theorem returnFromFrame {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 548#64) (aligned : s.spAligned = true) (readable : StackReadable s.mem s.sp) :
    WrapperSteps base (returnRows s) s (returned s) := by
  have restored := restorePairs image running pc aligned readable
  let t := restorePreserved s
  have tPC : t.pc = base + 568#64 := by
    simp [t, restorePreserved, saveSites, SaveSite.restore, pullPair, State.advancePC, State.writeReg64,
      pc, BitVec.add_assoc]
  have low : t.mem.canRead t.sp 8 = true := by
    change s.mem.canRead s.sp 8 = true
    simpa using readable 0 (by decide)
  have link : t.mem.canRead (t.sp + 8#64) 8 = true := readable 8 (by decide)
  have release := WrapperSteps.one (s := t) ⟨142, by decide⟩ tPC (by decide +kernel) image running
    (releaseEffect base t aligned low link)
  have releasedPC : (released s).pc = base + 572#64 := by
    change ((pullPair .x29 .lr 0 t).writeReg64 .sp (t.sp + 144#64)).pc = _
    simp [pullPair, State.advancePC, State.writeReg64, tPC, BitVec.add_assoc]
  have exit := WrapperSteps.one (s := released s) ⟨143, by decide⟩ releasedPC (by decide +kernel) image running
    (show (program base).evalInst (.ret .lr) (released s) = returned s by rfl)
  exact restored.append (release.append exit)

theorem returnedFrame (s : State) :
    (returned s).pc = s.mem.read64 (s.sp + 8#64) ∧ (returned s).sp = s.sp + 144#64 ∧
      (returned s).mem = s.mem ∧ (returned s).readReg64 .x0 = s.readReg64 .x0 ∧
      (returned s).status = s.status ∧ (returned s).trace = s.trace ∧
      (returned s).fs = s.fs ∧ (returned s).oracleIdx = s.oracleIdx := by
  simp [returned, released, restorePreserved, saveSites, SaveSite.restore, pullPair,
    State.advancePC, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]

end Snappy.FrameUncompress.ARM64
