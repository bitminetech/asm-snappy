import SnappyProofs.Uncompress.ARM64Stack
import SnappyProofs.Uncompress.ARM64Shape

namespace Snappy.Uncompress.ARM64

open Arm64
open SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (stackBase savePair reservedState frameState prelude
  savePreserved saveSites SaveSite StackWritable store_pair)

private theorem saved_at {base : Addr} {view : WrapperAddresses} {s : State} (index : Fin Image.arm64Words.length)
    (slot : SaveSite) (inside : slot.offset + 16 ≤ 128)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (instruction : decoded index = some (.stp .W64 slot.first slot.second
      (.Offset .sp (BitVec.ofNat 64 slot.offset))))
    (separate : StackCodeSeparate base s.sp) (writable : StackWritable s.mem s.sp)
    (aligned : s.spAligned = true)
    (projection : ∀ op ∈ memoryOperands index.val, s.readReg64 op.register = view.register index.val op.register) :
    Shaped base view [index.val] s (slot.save s) ∧
      Loaded base (slot.save s).mem ∧ StackWritable (slot.save s).mem s.sp := by
  have second : s.mem.canWrite (s.sp + BitVec.ofNat 64 slot.offset + 8#64) 8 = true := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using writable (slot.offset + 8) (by omega)
  have step := Shaped.one index pc instruction loaded running
    (store_pair (program base) s _ _ _ aligned (writable slot.offset (by omega)) second) projection
  refine ⟨step, loaded_after_pair loaded separate slot.offset inside slot.first slot.second, ?_⟩
  intro offset within
  simpa only [SaveSite.save, savePair, State.advancePC, State.setMem, write64_canWrite]
    using writable offset within

set_option maxHeartbeats 3500000 in
private theorem save_registers {base : Addr} {view : WrapperAddresses} {s : State}
    (image : Loaded base s.mem) (running : s.status = .Running) (pc : s.pc = base + 8#64)
    (aligned : s.spAligned = true) (separate : StackCodeSeparate base s.sp)
    (writable : StackWritable s.mem s.sp) (frame : s.sp = view.frame) :
    Shaped base view [2, 3, 4, 5, 6] s (savePreserved s) ∧ Loaded base (savePreserved s).mem := by
  let p1 := saveSites[0]'(by decide)
  let p2 := saveSites[1]'(by decide)
  let p3 := saveSites[2]'(by decide)
  let p4 := saveSites[3]'(by decide)
  let p5 := saveSites[4]'(by decide)
  let s1 := p1.save s
  let s2 := p2.save s1
  let s3 := p3.save s2
  let s4 := p4.save s3
  have at1 : s1.pc = base + 12#64 := by simp [s1, SaveSite.save, State.advancePC, State.setMem, pc, BitVec.add_assoc]
  have at2 : s2.pc = base + 16#64 := by simp [s2, SaveSite.save, State.advancePC, State.setMem, at1, BitVec.add_assoc]
  have at3 : s3.pc = base + 20#64 := by simp [s3, SaveSite.save, State.advancePC, State.setMem, at2, BitVec.add_assoc]
  have at4 : s4.pc = base + 24#64 := by simp [s4, SaveSite.save, State.advancePC, State.setMem, at3, BitVec.add_assoc]
  obtain ⟨step1, image1, write1⟩ := saved_at ⟨2, by decide⟩ p1 (by decide)
    image running pc (by decide +kernel) separate writable aligned
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;>
        simpa [WrapperAddresses.register, State.readReg64] using frame)
  obtain ⟨step2, image2, write2⟩ := saved_at ⟨3, by decide⟩ p2 (by decide)
    image1 running at1 (by decide +kernel) separate write1 aligned
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;>
        (change s.sp = view.frame; exact frame))
  obtain ⟨step3, image3, write3⟩ := saved_at ⟨4, by decide⟩ p3 (by decide)
    image2 running at2 (by decide +kernel) separate write2 aligned
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;>
        (change s.sp = view.frame; exact frame))
  obtain ⟨step4, image4, write4⟩ := saved_at ⟨5, by decide⟩ p4 (by decide)
    image3 running at3 (by decide +kernel) separate write3 aligned
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;>
        (change s.sp = view.frame; exact frame))
  obtain ⟨step5, image5, _⟩ := saved_at ⟨6, by decide⟩ p5 (by decide)
    image4 running at4 (by decide +kernel) separate write4 aligned
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;>
        (change s.sp = view.frame; exact frame))
  exact ⟨step1.append (step2.append (step3.append (step4.append step5))), image5⟩

set_option maxHeartbeats 3500000 in
theorem replay_shaped_prelude {base : Addr} {view : WrapperAddresses} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base) (aligned : s.spAligned = true)
    (alignedFrame : (stackBase s &&& 15#64) = 0#64)
    (separate : StackCodeSeparate base (stackBase s)) (writable : StackWritable s.mem (stackBase s))
    (entrySP : s.sp = view.stack) (frame : stackBase s = view.frame) :
    Shaped base view [0, 1, 2, 3, 4, 5, 6] s (prelude s) ∧ Loaded base (prelude s).mem := by
  have startPC : s.pc = base + BitVec.ofNat 64 (4 * (0 : Nat)) := by simpa using pc
  have enters := Shaped.one (view := view) (inst := .stp .W64 .x29 .lr (.PreIndex .sp (-128)))
    ⟨0, by decide⟩ startPC (by decide +kernel) image running (reserve_effect base s aligned writable)
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;> exact entrySP)
  have high : Loaded base (reservedState s).mem := by
    change Loaded base (savePair .x29 .lr (stackBase s) s)
    simpa only [BitVec.add_zero] using loaded_after_pair image separate 0 (by decide) .x29 .lr
  have enterPC : (reservedState s).pc = base + 4#64 := by
    simp [reservedState, State.advancePC, State.writeReg64, State.setMem, pc]
  have mark := Shaped.one (view := view) (inst := .addSubImm .W64 .ADD .x29 .sp 0 false)
    ⟨1, by decide⟩ enterPC (by decide +kernel) high running (frame_pointer base (reservedState s)) (by simp [memoryOperands])
  have savePC : (frameState s).pc = base + 8#64 := by
    simp [frameState, State.advancePC, State.writeReg64, enterPC, BitVec.add_assoc]
  have staysWritable : StackWritable (frameState s).mem (frameState s).sp := by
    intro off within
    simpa only [frameState, reservedState, savePair, State.advancePC, State.writeReg64, State.setMem,
      write64_canWrite] using writable off within
  have frameAligned : (frameState s).spAligned = true := by
    simp [State.spAligned, frameState, reservedState, State.advancePC, State.writeReg64, alignedFrame]
  obtain ⟨saves, loaded⟩ := save_registers (s := frameState s)
    high running savePC frameAligned separate staysWritable frame
  exact ⟨enters.append (mark.append saves), loaded⟩

theorem replay_prelude {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base) (aligned : s.spAligned = true)
    (alignedFrame : (stackBase s &&& 15#64) = 0#64)
    (separate : StackCodeSeparate base (stackBase s)) (writable : StackWritable s.mem (stackBase s)) :
    ∃ events, WrapperSteps base 7 events s (prelude s) ∧ Loaded base (prelude s).mem := by
  obtain ⟨steps, loaded⟩ := replay_shaped_prelude (view := ⟨s.sp, stackBase s, 0, 0⟩)
    image running pc aligned alignedFrame separate writable rfl rfl
  exact ⟨_, steps, loaded⟩

end Snappy.Uncompress.ARM64
