import SnappyProofs.CompressBlock.ARM64Trace
import SnappyProofs.CompressBlock.ARM64Permissions

namespace Snappy.CompressBlock.ARM64
open Arm64

private def spanLdp : Instr := .ldp .W64 false .x3 .x4 (.Offset .x0 0)
private def cursorLdr : Instr := .ldr .W64 .X64 false .x5 (.Offset .x2 0)
private def shortCmp : Instr := .addSubImm .W64 .SUBS .xzr .x4 17 false
private def shortBranch : Instr := .bCond .CC 0x2a0
private def emptyBranch : Instr := .cbz .W64 false .x4 0x80
private def publish : Instr := .str .X64 .x5 (.Offset .x2 0)
private def success : Instr := .moveWide .W64 .MOVZ .x0 0 0

private def atSite {base : Addr} {s t : State} {op : Instr}
    (i : Fin Image.arm64Words.length)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (decoded : decode Image.arm64Words[i] = some op)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (runningEnd : t.status = .Running)
    (eval : (program base).evalInst op s = t) :
    Retirement base op s t := ⟨i, pc, decoded, loaded, running, runningEnd, eval⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Exact invocation-bounded trace for an empty source: two descriptor
reads, the cursor read and publication, and eight linked retirements. -/
theorem empty_invocation {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (descRead : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (sizeRead : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (cursorRead : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (cursorWrite : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (outside : ∀ k < 8, OutsideCode base (s.readReg64 .x2 + BitVec.ofNat 64 k))
    (empty : s.mem.read64 (s.readReg64 .x0 + 8#64) = 0) :
    ∃ final trace, Invocation base s final 8 trace ∧
      final.mem = emptyMemory s ∧ final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
      final.status = .Running ∧
      trace = [
        .fetch base, .read (s.readReg64 .x0) 8, .read (s.readReg64 .x0 + 8#64) 8, .retire (base + 4#64),
        .fetch (base + 4#64), .read (s.readReg64 .x2) 8, .retire (base + 8#64),
        .fetch (base + 8#64), .retire (base + 12#64),
        .fetch (base + 12#64), .retire (base + 0x2ac#64),
        .fetch (base + 0x2ac#64), .retire (base + 0x32c#64),
        .fetch (base + 0x32c#64), .write (s.readReg64 .x2) 8, .retire (base + 0x330#64),
        .fetch (base + 0x330#64), .retire (base + 0x334#64),
        .fetch (base + 0x334#64), .retire (s.readReg64 .lr)] ∧ final.readReg64 .x5 = s.mem.read64 (s.readReg64 .x2) := by
  let ready := inputReady s
  have evalDesc : (program base).evalInst spanLdp s = descriptor s := by
    simp [Program.evalInst, spanLdp, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, Reg.x0, evalAddrMode, MemWidth.bytes, descriptor, descRead, sizeRead,
      Memory.readSized, State.writeReg]
  have ldp := atSite (base := base) (s := s) (t := descriptor s) (op := spanLdp) ⟨0, by rw [Image.arm64_size]; decide⟩
    (by simpa using pc) (by decide +kernel) loaded running running evalDesc
  have descPC : (descriptor s).pc = base + 4#64 := by
    simp [descriptor, State.advancePC, State.writeReg64, pc]
  have evalCursor : (program base).evalInst cursorLdr (descriptor s) = ready := by
    have address : (descriptor s).readReg64 .x2 = s.readReg64 .x2 := rfl
    have memory : (descriptor s).mem = s.mem := rfl
    simp [Program.evalInst, cursorLdr, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, Reg.x2, evalAddrMode, MemWidth.bytes, ready, inputReady, address, memory,
      cursorRead, Memory.readSized, State.writeReg]
  have ldr := atSite (base := base) (s := descriptor s) (t := ready) (op := cursorLdr) ⟨1, by rw [Image.arm64_size]; decide⟩
    descPC (by decide +kernel) loaded running running evalCursor
  have readyPC : ready.pc = base + 8#64 := by
    change (descriptor s).pc + 4#64 = _
    rw [descPC, BitVec.add_assoc]
    rfl
  let compared := lengthCompared base s
  have cmp := atSite (base := base) (s := ready) (t := compared) (op := shortCmp)
    ⟨2, by rw [Image.arm64_size]; decide⟩ readyPC (by decide +kernel) loaded running running rfl
  have cmpPC : compared.pc = base + 12#64 := by
    change ready.pc + 4#64 = _
    rw [readyPC, BitVec.add_assoc]
    rfl
  let small := smallPath base s
  have carry : compared.pstate.c = false := by
    change (evalAddSub .W64 .SUBS (s.mem.read64 (s.readReg64 .x0 + 8#64)) 17#64 none).2.get!.c = false
    rw [empty]
    decide +kernel
  have evalSmall : (program base).evalInst shortBranch compared = small := by
    change (if !compared.pstate.c then compared.setPC (compared.pc + 0x2a0#64)
      else compared.advancePC) = _
    rw [carry, cmpPC, BitVec.add_assoc]
    rfl
  have short := atSite (base := base) (s := compared) (t := small) (op := shortBranch) ⟨3, by rw [Image.arm64_size]; decide⟩
    cmpPC (by decide +kernel) loaded running running evalSmall
  let target := small.setPC (base + 0x32c#64)
  have skip : (program base).evalInst emptyBranch small = target := by
    change (if s.mem.read64 (s.readReg64 .x0 + 8#64) == 0 then
      small.setPC ((base + 0x2ac#64) + 0x80#64) else small.advancePC) = _
    rw [empty, BitVec.add_assoc]
    rfl
  have jump := atSite (base := base) (s := small) (t := target) (op := emptyBranch) ⟨171, by rw [Image.arm64_size]; decide⟩
    rfl (by decide +kernel) loaded running running skip
  let written := (target.setMem (emptyMemory s)).advancePC
  have publishEval : (program base).evalInst publish target = written := by
    have address : target.readReg64 .x2 = s.readReg64 .x2 := rfl
    have value : target.readReg64 .x5 = s.mem.read64 (s.readReg64 .x2) := rfl
    have memory : target.mem = s.mem := rfl
    simp [Program.evalInst, publish, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, Reg.x2, evalAddrMode, MemWidth.bytes, address, value, memory,
      cursorWrite, Memory.writeSized, written, emptyMemory]
  have store := atSite (base := base) (s := target) (t := written) (op := publish) ⟨203, by rw [Image.arm64_size]; decide⟩
    rfl (by decide +kernel) loaded running running publishEval
  have imageEnd : HasImage base (emptyMemory s) := write_word_preserves_image loaded outside
  have writtenPC : written.pc = base + 0x330#64 := by
    change base + 0x32c#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  let marked := (written.writeReg64 .x0 0).advancePC
  have mark := atSite (base := base) (s := written) (t := marked) (op := success)
    ⟨204, by rw [Image.arm64_size]; decide⟩ writtenPC (by decide +kernel) imageEnd running running rfl
  have markedPC : marked.pc = base + 0x334#64 := by
    change written.pc + 4#64 = _
    rw [writtenPC, BitVec.add_assoc]
    rfl
  let final := marked.setPC (s.readReg64 .lr)
  have ret := atSite (base := base) (s := marked) (t := final) (op := .ret .lr)
    ⟨205, by rw [Image.arm64_size]; decide⟩ markedPC (by decide +kernel) imageEnd running running rfl
  refine ⟨final, _, .executed ldp (by intro r h; cases h)
    (.executed ldr (by intro r h; cases h) (.executed cmp (by intro r h; cases h)
    (.executed short (by intro r h; cases h) (.executed jump (by intro r h; cases h)
    (.executed store (by intro r h; cases h) (.executed mark (by intro r h; cases h) (.returned ret))))))),
    rfl, rfl, rfl, running, ?_, rfl⟩
  simp [observation, dataAccess, spanLdp, cursorLdr, shortCmp, shortBranch, emptyBranch,
    publish, success, evalAddrMode, MemWidth.bytes, descPC, readyPC, cmpPC,
    writtenPC, markedPC, pc, final, target, small, smallPath, State.setPC]
  exact ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

end Snappy.CompressBlock.ARM64
