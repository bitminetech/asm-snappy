import SnappyProofs.CompressBlock.ARM64Counted
import SnappyProofs.CompressBlock.ARM64Permissions

namespace Snappy.CompressBlock.ARM64

open Arm64

private def releaseCursor : Instr := .str .X64 .x5 (.Offset .x2 0)
private def markSuccess : Instr := .moveWide .W64 .MOVZ .x0 0 0
private def returnLink : Instr := .ret .lr

/-- The common return path publishes the cursor and success, then returns
to the current link register. Code and cursor storage are disjoint. -/
theorem release_steps {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 0x32c#64)
    (writable : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (outside : ∀ k < 8, OutsideCode base (s.readReg64 .x2 + BitVec.ofNat 64 k)) :
    ∃ final, FetchedSteps base s final ∧ final.readReg64 .x0 = 0 ∧
      final.mem = s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x5) ∧
      final.pc = s.readReg64 .lr ∧
      final.sp = s.sp ∧ final.status = .Running ∧
      (ReturnOutside base s → ∃ log, Invocation base s final 3 log) ∧
      final.readReg64 .x5 = s.readReg64 .x5 := by
  let memory := s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x5)
  let written := (s.setMem memory).advancePC
  have stored := fetchedAt (s := s) (index := ⟨203, by rw [Image.arm64_size]; decide⟩)
    (inst := releaseCursor) loaded running pc (by decide +kernel)
  have evalStore : (program base).evalInst releaseCursor s = written := by
    simp [Program.evalInst, releaseCursor, execInstWithSvc, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Reg.x2, evalAddrMode, MemWidth.bytes, writable,
      Memory.writeSized, written, memory]
  rw [evalStore] at stored
  let marked := (written.writeReg64 .x0 0).advancePC
  have afterStore : HasImage base memory := write_word_preserves_image loaded outside
  have markPC : written.pc = base + 0x330#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have mark : FetchedStep base written marked :=
    fetchedAt (index := ⟨204, by rw [Image.arm64_size]; decide⟩) (inst := markSuccess)
      afterStore running markPC (by decide +kernel)
  have retPC : marked.pc = base + 0x334#64 := by
    change written.pc + 4#64 = _
    rw [markPC, BitVec.add_assoc]
    rfl
  let final := marked.setPC (s.readReg64 .lr)
  have ret : FetchedStep base marked final :=
    fetchedAt (index := ⟨205, by rw [Image.arm64_size]; decide⟩) (inst := returnLink)
      afterStore running retPC (by decide +kernel)
  refine ⟨final, .step stored (.step mark (.step ret (.refl _))), rfl, rfl, rfl, rfl, running, ?_, rfl⟩
  intro continuation
  have last : Retirement base (.ret .lr) marked final :=
    ⟨⟨205, by rw [Image.arm64_size]; decide⟩, retPC, by decide +kernel,
      afterStore, running, running, rfl⟩
  exact CountedSteps.prepend (.step stored (.step mark (.refl _))) continuation (.returned last)

end Snappy.CompressBlock.ARM64
