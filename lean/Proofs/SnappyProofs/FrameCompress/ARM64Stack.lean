import SnappyProofs.FrameCompress.ARM64Schedule
import SnappyProofs.FrameCompress.ARM64Entry
import SnappyProofs.GetUncompressedLength.ARM64Stack

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.UncompressBlock.ARM64 (Access)
open Snappy.GetUncompressedLength.ARM64 (
  stackBase reservedState frameState prelude savePair SaveSite saveSites savePreserved
  StackWritable store_pair prelude_placement)

private theorem mask_aligned (word : Addr) (aligned : word.toNat % 16 = 0) :
  word &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change word.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

def CodeSeparate (base frame : Addr) : Prop :=
  ∀ (site : Fin Image.arm64Words.length) lane, lane < 4 → ∀ offset < 128,
    base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠ frame + BitVec.ofNat 64 offset

theorem Entry.code_stack_separate {s : Invocation} (entry : Entry s) :
    CodeSeparate s.place.code (stackFloor s.cpu) := by
  intro site lane laneFits off offFits equal
  have code := entry.mapped (wrapperRegion s.place) (by simp [borrowed, executable])
  have frame := entry.mapped (frameRegion s) (by simp)
  have separate := entry.stackSeparate (wrapperRegion s.place) (by simp [borrowed, executable])
  change s.place.code.toNat + 480 ≤ 2 ^ 56 at code
  change (stackFloor s.cpu).toNat + 128 ≤ 2 ^ 56 at frame
  have address := congrArg BitVec.toNat equal
  have siteFits : site.val < 120 := site.isLt
  have word (base : Addr) (a : Nat) (fits : base.toNat + a < 2 ^ 64) :
      (base + BitVec.ofNat 64 a).toNat = base.toNat + a := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt fits]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, word _ _ (by omega), word _ _ (by omega)] at address
  change 128 = 0 ∨ 480 = 0 ∨ (stackFloor s.cpu).toNat + 128 ≤ s.place.code.toNat ∨
    s.place.code.toNat + 480 ≤ (stackFloor s.cpu).toNat at separate
  rcases separate with empty | empty | left | right <;> omega

theorem loaded_stack_pair {base frame : Addr} {s : State} (loaded : Loaded base s.mem)
    (separate : CodeSeparate base frame) (offset : Nat) (fits : offset + 16 ≤ 128) (first second : Reg) :
    Loaded base (savePair first second (frame + BitVec.ofNat 64 offset) s) := by
  unfold savePair
  apply Loaded.write64 (Loaded.write64 loaded _ _ ?_) _ _ ?_
  · intro site lane laneFits i inside
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using separate site lane laneFits (offset + i) (by omega)
  · intro site lane laneFits i inside
    have power : frame + BitVec.ofNat 64 offset + 8#64 + BitVec.ofNat 64 i =
        frame + BitVec.ofNat 64 (offset + 8 + i) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_add]
      simp only [BitVec.add_assoc]
    change base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠
      frame + BitVec.ofNat 64 offset + 8#64 + BitVec.ofNat 64 i
    rw [power]
    exact separate site lane laneFits (offset + 8 + i) (by omega)

private theorem reserve_effect (base : Addr) (s : State) (aligned : s.spAligned = true)
    (writable : StackWritable s.mem (stackBase s)) :
    (program base).evalInst (.stp .W64 .x29 .lr (.PreIndex .sp (-128))) s = reservedState s := by
  have first := writable 0 (by decide)
  have second := writable 8 (by decide)
  simp only [stackBase, BitVec.sub_eq_add_neg] at first second
  simp only [BitVec.add_zero] at first
  change s.mem.canWrite (s.sp + 0xffffffffffffff80#64) 8 = true at first
  change s.mem.canWrite (s.sp + 0xffffffffffffff80#64 + 8#64) 8 = true at second
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, Memory.writeSized, MemWidth.bytes, reservedState,
    stackBase, savePair, BitVec.sub_eq_add_neg, aligned, first, second]

private theorem mark_frame (base : Addr) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD .x29 .sp 0 false) s =
      (s.writeReg64 .x29 s.sp).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg, State.readReg64, Snappy.FrameCompressSize.ARM64.model_add_result]

private theorem save_at {base : Addr} {s : State} (index : Fin Image.arm64Words.length) (slot : SaveSite)
    (fits : slot.offset + 16 ≤ 128) (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (instruction : decoded index = some (.stp .W64 slot.first slot.second
      (.Offset .sp (BitVec.ofNat 64 slot.offset)))) (separate : CodeSeparate base s.sp)
    (writable : StackWritable s.mem s.sp) (aligned : s.spAligned = true) :
    LocalPath base 1 (Schedule.savePair base index.val s.sp slot.offset) s (slot.save s) ∧ Loaded base (slot.save s).mem ∧
      StackWritable (slot.save s).mem s.sp := by
  have second : s.mem.canWrite (s.sp + BitVec.ofNat 64 slot.offset + 8#64) 8 = true := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using writable (slot.offset + 8) (by omega)
  have effect := store_pair (program base) s slot.first slot.second (BitVec.ofNat 64 slot.offset) aligned
    (writable slot.offset (by omega)) second
  have path := LocalPath.one index pc instruction image running effect
  refine ⟨?_,
    loaded_stack_pair image separate slot.offset fits slot.first slot.second, ?_⟩
  · simpa [Schedule.savePair, Schedule.fetch, Schedule.write, instructionAccess, evalAddrMode, pc, State.readReg64, SaveSite.save,
      show (RegWidth.W64 == RegWidth.W32) = false from rfl] using path
  intro offset within
  simpa only [SaveSite.save, savePair, State.advancePC, State.setMem, write64_canWrite] using writable offset within

set_option maxHeartbeats 3500000 in
private theorem save_registers {base : Addr} {s : State}
    (image : Loaded base s.mem) (running : s.status = .Running) (pc : s.pc = base + 8#64)
    (aligned : s.spAligned = true) (separate : CodeSeparate base s.sp)
    (writable : StackWritable s.mem s.sp) :
    LocalPath base 5 (Schedule.preserved base s.sp) s (savePreserved s) ∧ Loaded base (savePreserved s).mem := by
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
  obtain ⟨pth1, im1, wr1⟩ := save_at ⟨2, by decide⟩ p1 (by decide) image running pc
    (by decide +kernel) separate writable aligned
  obtain ⟨pth2, im2, wr2⟩ := save_at ⟨3, by decide⟩ p2 (by decide) im1 running at1
    (by decide +kernel) separate wr1 aligned
  obtain ⟨pth3, im3, wr3⟩ := save_at ⟨4, by decide⟩ p3 (by decide) im2 running at2
    (by decide +kernel) separate wr2 aligned
  obtain ⟨pth4, im4, wr4⟩ := save_at ⟨5, by decide⟩ p4 (by decide) im3 running at3
    (by decide +kernel) separate wr3 aligned
  obtain ⟨pth5, im5, _⟩ := save_at ⟨6, by decide⟩ p5 (by decide) im4 running at4
    (by decide +kernel) separate wr4 aligned
  exact ⟨pth1.append (pth2.append (pth3.append (pth4.append pth5))), im5⟩

set_option maxHeartbeats 1500000 in
theorem replay_prologue_observed {s : Invocation} (entry : Entry s) :
    LocalPath s.place.code 7 (Schedule.prologue s.place.code (stackBase s.cpu)) s.cpu (prelude s.cpu) ∧
      Loaded s.place.code (prelude s.cpu).mem := by
  have aligned : s.cpu.spAligned = true := by
    simp [State.spAligned, mask_aligned _ entry.stackAligned]
  have separate : CodeSeparate s.place.code (stackBase s.cpu) := entry.code_stack_separate
  have startPC : s.cpu.pc = s.place.code + BitVec.ofNat 64 (4 * (0 : Nat)) := by simpa using entry.pc
  have first := LocalPath.one (ins := .stp .W64 .x29 .lr (.PreIndex .sp (-128))) ⟨0, by decide⟩
    startPC (by decide +kernel) entry.image entry.running (reserve_effect _ _ aligned entry.stackWrite)
  have image : Loaded s.place.code (reservedState s.cpu).mem := by
    change Loaded s.place.code (savePair .x29 .lr (stackBase s.cpu) s.cpu)
    simpa only [BitVec.add_zero] using loaded_stack_pair entry.image separate 0 (by decide) .x29 .lr
  have afterReserve : (reservedState s.cpu).pc = s.place.code + 4#64 := by
    simp [reservedState, State.advancePC, State.writeReg64, State.setMem, entry.pc]
  have marked := LocalPath.one (ins := .addSubImm .W64 .ADD .x29 .sp 0 false) ⟨1, by decide⟩ afterReserve
    (by decide +kernel) image entry.running (mark_frame _ _)
  have markedPC : (frameState s.cpu).pc = s.place.code + 8#64 := by
    simp [frameState, State.advancePC, State.writeReg64, afterReserve, BitVec.add_assoc]
  have writable : StackWritable (frameState s.cpu).mem (frameState s.cpu).sp := by
    intro off within
    simpa only [frameState, reservedState, savePair, State.advancePC, State.writeReg64, State.setMem,
      write64_canWrite, stackBase, stackFloor] using entry.stackWrite off within
  have frameAlignment : (stackBase s.cpu &&& 15#64) = 0#64 := by
    apply mask_aligned
    rw [stackBase, BitVec.toNat_sub_of_le entry.frameAboveZero]
    have before := entry.stackAligned
    change (s.cpu.sp.toNat - 128) % 16 = 0
    omega
  have frameAligned : (frameState s.cpu).spAligned = true := by
    simp [State.spAligned, frameState, reservedState, State.advancePC, State.writeReg64, frameAlignment]
  have framedImage : Loaded s.place.code (frameState s.cpu).mem := image
  obtain ⟨rest, live⟩ := save_registers framedImage entry.running markedPC frameAligned separate writable
  have starter : LocalPath s.place.code 1
      (Schedule.savePair s.place.code 0 (stackBase s.cpu) 0) s.cpu (reservedState s.cpu) := by
    simpa [Schedule.savePair, Schedule.fetch, Schedule.write, instructionAccess, evalAddrMode,
      entry.pc, stackBase, BitVec.sub_eq_add_neg, State.readReg64,
      show (RegWidth.W64 == RegWidth.W32) = false from rfl] using first
  have frame : LocalPath s.place.code 1 [Schedule.fetch s.place.code 4]
      (reservedState s.cpu) (frameState s.cpu) := by
    simpa [Schedule.fetch, instructionAccess, Snappy.UncompressBlock.ARM64.instructionAccess, afterReserve, frameState] using marked
  exact ⟨(starter.append frame).append rest, live⟩

theorem replay_prologue {s : Invocation} (entry : Entry s) :
    ∃ trace, LocalPath s.place.code 7 trace s.cpu (prelude s.cpu) ∧ Loaded s.place.code (prelude s.cpu).mem := by
  exact ⟨_, replay_prologue_observed entry⟩

end Snappy.FrameCompress.ARM64
