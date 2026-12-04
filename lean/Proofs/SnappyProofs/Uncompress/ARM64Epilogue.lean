import SnappyProofs.Uncompress.ARM64Capacity
import SnappyProofs.GetUncompressedLength.ARM64Stack

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (SaveSite StackReadable saveSites restorePreserved
  pullPair restore_pair restoredState epilogue)

private theorem restore_at {base : Addr} {view : WrapperAddresses} {s : State} (index : Fin Image.arm64Words.length)
    (slot : SaveSite) (inside : slot.offset + 16 ≤ 128)
    (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (instruction : decoded index = some (.ldp .W64 false slot.first slot.second
      (.Offset .sp (BitVec.ofNat 64 slot.offset))))
    (aligned : s.spAligned = true) (readable : StackReadable s.mem s.sp)
    (projection : ∀ op ∈ memoryOperands index.val, s.readReg64 op.register = view.register index.val op.register) :
    Shaped base view [index.val] s (slot.restore s) := by
  have first := readable slot.offset (by omega)
  have second : s.mem.canRead (s.sp + BitVec.ofNat 64 slot.offset + 8#64) 8 = true := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using readable (slot.offset + 8) (by omega)
  exact Shaped.one index pc instruction image running
    (restore_pair (program base) s slot.first slot.second _ aligned first second) projection

set_option maxHeartbeats 4000000 in
private theorem restore_registers {base : Addr} {view : WrapperAddresses} {s : State}
    (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = restoreEntry base) (aligned : s.spAligned = true)
    (readable : StackReadable s.mem s.sp) (frame : s.sp = view.frame) :
    Shaped base view [38, 39, 40, 41, 42] s (restorePreserved s) := by
  let p1 := saveSites[4]'(by decide)
  let p2 := saveSites[3]'(by decide)
  let p3 := saveSites[2]'(by decide)
  let p4 := saveSites[1]'(by decide)
  let p5 := saveSites[0]'(by decide)
  let s1 := p1.restore s
  let s2 := p2.restore s1
  let s3 := p3.restore s2
  let s4 := p4.restore s3
  have at1 : s1.pc = base + 156#64 := by simp [s1, SaveSite.restore, pullPair, State.advancePC,
    State.writeReg64, pc, restoreEntry, BitVec.add_assoc]
  have at2 : s2.pc = base + 160#64 := by simp [s2, SaveSite.restore, pullPair, State.advancePC,
    State.writeReg64, at1, BitVec.add_assoc]
  have at3 : s3.pc = base + 164#64 := by simp [s3, SaveSite.restore, pullPair, State.advancePC,
    State.writeReg64, at2, BitVec.add_assoc]
  have at4 : s4.pc = base + 168#64 := by simp [s4, SaveSite.restore, pullPair, State.advancePC,
    State.writeReg64, at3, BitVec.add_assoc]
  have step1 := restore_at (view := view) ⟨38, by decide⟩ p1 (by decide)
    image running pc (by decide +kernel) aligned readable
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;> exact frame)
  have step2 := restore_at (view := view) ⟨39, by decide⟩ p2 (by decide)
    (s := s1) image running at1 (by decide +kernel) aligned readable
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;> exact frame)
  have step3 := restore_at (view := view) ⟨40, by decide⟩ p3 (by decide)
    (s := s2) image running at2 (by decide +kernel) aligned readable
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;> exact frame)
  have step4 := restore_at (view := view) ⟨41, by decide⟩ p4 (by decide)
    (s := s3) image running at3 (by decide +kernel) aligned readable
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;> exact frame)
  have step5 := restore_at (view := view) ⟨42, by decide⟩ p5 (by decide)
    (s := s4) image running at4 (by decide +kernel) aligned readable
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;> exact frame)
  exact step1.append (step2.append (step3.append (step4.append step5)))

private theorem restore_frame_value (base : Addr) (s : State)
    (aligned : s.spAligned = true) (first : s.mem.canRead s.sp 8 = true)
    (second : s.mem.canRead (s.sp + 8#64) 8 = true) :
    (program base).evalInst (.ldp .W64 false .x29 .lr (.PostIndex .sp 128)) s =
      (pullPair .x29 .lr 0 s).writeReg64 .sp (s.sp + 128#64) := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg64, State.writeReg, State.advancePC, pullPair,
    Memory.readSized, MemWidth.bytes, aligned, first, second]

set_option maxHeartbeats 4000000 in
theorem replay_epilogue_shape {base : Addr} {view : WrapperAddresses} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = restoreEntry base)
    (aligned : s.spAligned = true) (readable : StackReadable s.mem s.sp) (frame : s.sp = view.frame) :
    Shaped base view [38, 39, 40, 41, 42, 43, 44] s (epilogue s) := by
  let restored := restorePreserved s
  have restores := restore_registers image running pc aligned readable frame
  have loadPC : restored.pc = base + 172#64 := by
    simp [restored, restorePreserved, saveSites, SaveSite.restore, pullPair, State.writeReg64,
      State.advancePC, pc, restoreEntry, BitVec.add_assoc]
  have low : s.mem.canRead s.sp 8 = true := by simpa using readable 0 (by decide)
  have high := readable 8 (by decide)
  have pop := Shaped.one (view := view) ⟨43, by decide⟩ loadPC (by decide +kernel) image running
    (restore_frame_value base restored aligned low high)
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;> exact frame)
  have returnPC : (restoredState s).pc = base + 176#64 := by
    change restored.pc + 4#64 = base + 176#64
    simp [loadPC, BitVec.add_assoc]
  have complete := Shaped.one (view := view) ⟨44, by decide⟩ returnPC (by decide +kernel) image running
    (show (program base).evalInst (.ret .lr) (restoredState s) = epilogue s from rfl) (by simp [memoryOperands])
  exact restores.append (pop.append complete)

theorem replay_epilogue {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = restoreEntry base)
    (aligned : s.spAligned = true) (readable : StackReadable s.mem s.sp) :
    ∃ events, WrapperSteps base 7 events s (epilogue s) :=
  ⟨_, replay_epilogue_shape (view := ⟨0, s.sp, 0, 0⟩) image running pc aligned readable rfl⟩

end Snappy.Uncompress.ARM64
