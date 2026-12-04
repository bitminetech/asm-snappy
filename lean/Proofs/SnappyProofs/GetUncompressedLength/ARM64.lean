import Arm64.Trusted.ISA.Semantics
import SnappyModels.GetUncompressedLength
import SnappyProofs.ReadLength.ARM64Contract
import SnappyProofs.FrameCompressSize.ARM64

namespace Snappy.GetUncompressedLength.ARM64

open Arm64

abbrev Addr := BitVec 64

def readerDelta : Addr := -1760

def program (base : Addr) : Program :=
  .ofWords base Image.arm64Words [] noSyscalls

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-128)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x19 .x20 (.Offset .sp 16),
   .stp .W64 .x21 .x22 (.Offset .sp 32),
   .stp .W64 .x23 .x24 (.Offset .sp 48),
   .stp .W64 .x25 .x26 (.Offset .sp 64),
   .stp .W64 .x27 .x28 (.Offset .sp 80),
   .logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0,
   .ldr .W64 .X64 false .x9 (.Offset .x0 8),
   .addSubShift .W64 .ADD .x9 .x0 .x9 .LSL 0,
   .ldr .W64 .X64 false .x10 (.Offset .x0 16),
   .stp .W64 .x9 .x10 (.Offset .sp 96),
   .addSubImm .W64 .ADD .x0 .sp 96 false,
   .addSubImm .W64 .ADD .x1 .sp 112 false,
   .bl (-1816),
   .cbz .W64 true .x0 12,
   .ldr .W64 .X64 false .x9 (.Offset .sp 112),
   .str .X64 .x9 (.Offset .x19 0),
   .ldp .W64 false .x27 .x28 (.Offset .sp 80),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 128),
   .ret .lr]

theorem decode_image : Image.arm64Words.map decode = instructions.map some := by
  decide +kernel

def HasImage (base : Addr) (mem : Memory) : Prop :=
  ∀ i : Fin Image.arm64Words.length,
    let addr := base + BitVec.ofNat 64 (4 * i.val)
    addr.toNat % 4 = 0 ∧ mem.canExec addr 4 = true ∧ mem.read32 addr = Image.arm64Words[i]

theorem stepAt {base : Addr} {initial : State} {index : Fin Image.arm64Words.length}
    {inst : Instr} (loaded : HasImage base initial.mem) (running : initial.status = .Running)
    (pc : initial.pc = base + BitVec.ofNat 64 (4 * index.val))
    (decoded : decode Image.arm64Words[index] = some inst) :
    Step (program base) initial ((program base).evalInst inst initial) := by
  obtain ⟨aligned, executable, bytes⟩ := loaded index
  refine .exec running ?_
  rw [pc]
  change (if (base + BitVec.ofNat 64 (4 * index.val)).toNat % 4 ≠ 0 then none
    else if !(initial.mem.canExec (base + BitVec.ofNat 64 (4 * index.val)) 4) then none
    else decode (initial.mem.read32 (base + BitVec.ofNat 64 (4 * index.val)))) = some inst
  rw [ite_eq_right (not_not_intro aligned)]
  simpa only [executable, Bool.not_true, Bool.false_eq_true, ite_false, bytes] using decoded

/-- The fetched call enters the local helper and records the exact continuation. -/
theorem reader_call {base : Addr} {initial : State} (loaded : HasImage base initial.mem)
    (running : initial.status = .Running) (pc : initial.pc = base + 56) :
    let target := (initial.writeReg64 .lr (base + 60)).setPC (base + readerDelta)
    Step (program base) initial target := by
  have step := stepAt (index := ⟨14, by decide⟩) (inst := .bl (-1816)) loaded running pc (by decide +kernel)
  simpa [Program.evalInst, execInstWithSvc, pc, readerDelta, BitVec.add_assoc] using step

/-- Both arms of the result dispatch fetch the recorded conditional branch.
The failure arm jumps straight to the register restore sequence. -/
theorem dispatch {base : Addr} {initial : State} (loaded : HasImage base initial.mem)
    (running : initial.status = .Running) (pc : initial.pc = base + 60) :
    Step (program base) initial
      (initial.setPC (base + if initial.readReg64 .x0 = 0 then 64 else 72)) := by
  have step := stepAt (index := ⟨15, by decide⟩) (inst := .cbz .W64 true .x0 12)
    loaded running pc (by decide +kernel)
  change Step (program base) initial
    (if ((initial.readReg64 .x0 == 0#64) != true) then
      initial.setPC (initial.pc + 12) else initial.advancePC) at step
  by_cases ok : initial.readReg64 .x0 = 0#64 <;>
    simpa [pc, ok, State.setPC, State.advancePC, BitVec.add_assoc] using step

def loadLocalLength (s : State) : State :=
  (s.writeReg64 .x9 (s.mem.read64 (s.sp + 112))).advancePC

def publishLength (s : State) : State :=
  ({s with mem := s.mem.write64 (s.readReg64 .x19) (s.readReg64 .x9)}).advancePC

/-- The successful continuation publishes the reader's local length exactly
once. The store uses the caller output pointer saved in X19. -/
theorem publish_steps {base : Addr} {initial : State}
    (loaded : HasImage base initial.mem) (running : initial.status = .Running)
    (pc : initial.pc = base + 64)
    (aligned : initial.spAligned = true)
    (readable : initial.mem.canRead (initial.sp + 112#64) 8 = true)
    (writable : initial.mem.canWrite (initial.readReg64 .x19) 8 = true) :
    Steps (program base) initial (publishLength (loadLocalLength initial)) := by
  have load := stepAt (index := ⟨16, by decide⟩)
    (inst := .ldr .W64 .X64 false .x9 (.Offset .sp 112))
    loaded running pc (by decide +kernel)
  have loadEq : (program base).evalInst (.ldr .W64 .X64 false .x9 (.Offset .sp 112)) initial =
      loadLocalLength initial := by
    change (if !initial.spAligned then initial.setStatus (.Exception "SP alignment fault")
       else if !initial.mem.canRead (initial.sp + 112#64) 8 then initial.setStatus (.Exception "permission fault")
       else (initial.writeReg64 .x9 (initial.mem.read64 (initial.sp + 112#64))).advancePC) = loadLocalLength initial
    simp [aligned, readable, loadLocalLength]
  rw [loadEq] at load
  have store : Step (program base) (loadLocalLength initial)
      (publishLength (loadLocalLength initial)) := by
    have live := stepAt (index := ⟨17, by decide⟩)
      (inst := .str .X64 .x9 (.Offset .x19 0))
      (initial := loadLocalLength initial)
      (by simpa [loadLocalLength, State.writeReg64, State.writeReg, State.advancePC] using loaded)
      (by simpa [loadLocalLength, State.writeReg64, State.writeReg, State.advancePC] using running)
      (by simp [loadLocalLength, State.writeReg64, State.advancePC, pc, BitVec.add_assoc])
      (by decide +kernel)
    change initial.mem.canWrite (initial.regs.regs 19#5) 8 = true at writable
    simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, State.readReg64, State.readReg, RegFile.read, RegFile.write,
      Memory.writeSized, MemWidth.bytes, publishLength, loadLocalLength, State.advancePC, State.setMem,
      State.writeReg64, State.writeReg, Reg.x19, Reg.x9, writable] using live
  exact .step load (.step store (.refl _))

/-- A saved pair occupies two adjacent eight-byte stack slots. -/
def savePair (first second : Reg) (address : Addr) (state : State) : Memory :=
  (state.mem.write64 address (state.readReg64 first)).write64 (address + 8) (state.readReg64 second)

theorem reserve_frame {base : Addr} {initial : State}
    (loaded : HasImage base initial.mem) (running : initial.status = .Running)
    (pc : initial.pc = base) (aligned : initial.spAligned = true)
    (first : initial.mem.canWrite (initial.sp - 128#64) 8 = true)
    (second : initial.mem.canWrite (initial.sp - 128#64 + 8#64) 8 = true) :
    let frame := initial.sp - 128
    Step (program base) initial
      (((initial.setMem (savePair .x29 .lr frame initial)).writeReg64 .sp frame).advancePC) := by
  have step := stepAt (index := ⟨0, by decide⟩)
    (inst := .stp .W64 .x29 .lr (.PreIndex .sp (-128)))
    loaded running (by simpa using pc) (by decide +kernel)
  rw [BitVec.sub_eq_add_neg] at first second
  change initial.mem.canWrite (initial.sp + 0xffffffffffffff80#64) 8 = true at first
  change initial.mem.canWrite (initial.sp + 0xffffffffffffff80#64 + 8#64) 8 = true at second
  simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, Memory.writeSized, MemWidth.bytes, savePair,
    BitVec.sub_eq_add_neg, aligned, first, second] using step

/-- Model the pair store shared by the routine's register saves and its local
Span descriptor. Both checks refer to the original memory permissions. -/
theorem store_pair (p : Program) (state : State) (firstReg secondReg : Reg) (offset : Addr)
    (aligned : state.spAligned = true) (first : state.mem.canWrite (state.sp + offset) 8 = true)
    (second : state.mem.canWrite (state.sp + offset + 8#64) 8 = true) :
    p.evalInst (.stp .W64 firstReg secondReg (.Offset .sp offset)) state =
      (state.setMem (savePair firstReg secondReg (state.sp + offset) state)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, Memory.writeSized, MemWidth.bytes, savePair, aligned, first, second]

theorem restore_pair (p : Program) (state : State) (firstReg secondReg : Reg) (offset : Addr)
    (aligned : state.spAligned = true) (first : state.mem.canRead (state.sp + offset) 8 = true)
    (second : state.mem.canRead (state.sp + offset + 8#64) 8 = true) :
    p.evalInst (.ldp .W64 false firstReg secondReg (.Offset .sp offset)) state =
      ((state.writeReg64 firstReg (state.mem.read64 (state.sp + offset))).writeReg64
        secondReg (state.mem.read64 (state.sp + offset + 8))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg, Memory.readSized, MemWidth.bytes, aligned, first, second]

open Snappy.ReadLength.ARM64 (Path Event CallState callEntry callRuns callReference callABI)
open Snappy.ReadLength.ARM64 renaming program → readerProgram

private theorem hookless_fetch (base other : Addr) (code otherCode : List (BitVec 32))
    (mem : Memory) (pc : Addr) :
    (Program.ofWords base code [] noSyscalls).fetchMem mem pc =
      (Program.ofWords other otherCode [] noSyscalls).fetchMem mem pc := rfl

private theorem hookless_eval (base other : Addr) (code otherCode : List (BitVec 32))
    (inst : Instr) (s : State) :
    (Program.ofWords base code [] noSyscalls).evalInst inst s =
      (Program.ofWords other otherCode [] noSyscalls).evalInst inst s := rfl

private theorem same_fetch (base : Addr) (mem : Memory) (pc : Addr) :
    (readerProgram (base + readerDelta)).fetchMem mem pc = (program base).fetchMem mem pc := by
  exact hookless_fetch (base + readerDelta) base Snappy.ReadLength.Image.arm64Words Image.arm64Words mem pc

private theorem same_eval (base : Addr) (inst : Instr) (s : State) :
    (readerProgram (base + readerDelta)).evalInst inst s = (program base).evalInst inst s := by
  exact hookless_eval (base + readerDelta) base Snappy.ReadLength.Image.arm64Words Image.arm64Words inst s

set_option maxRecDepth 32768 in
private theorem local_reader_step {base : Addr} {s t : State}
    (step : Step (readerProgram (base + readerDelta)) s t) : Step (program base) s t := by
  cases step with
  | exec running fetched =>
    rw [same_eval]
    exact .exec running ((same_fetch _ _ _) ▸ fetched)
  | halt_unmapped running absent _ =>
    exact .halt_unmapped running ((same_fetch _ _ _) ▸ absent) rfl
  | extern _ stub _ _ => cases stub
  | extern_fault _ stub _ => cases stub

set_option maxRecDepth 8192 in
private theorem local_reader_path {base : Addr} {s t : State} {trace : List Event}
    (path : Path (base + readerDelta) trace s t) : Steps (program base) s t := by
  induction path with
  | refl => exact .refl _
  | step retired _ rest => exact .step (local_reader_step retired.actual) rest

/-- Compose the local reader's verified fetched execution with the wrapper's
image and instruction semantics. A wrapper entry proof supplies the callee
grants for the Span and Length stack records. -/
theorem run_local_reader (verified : SnappyProofs.Equal Snappy.ReadLength.ARM64.contract)
    {base : Addr} {start : CallState} (placement : start.call.codeBase = base + readerDelta)
    (entry : callEntry start) :
    ∃ finish count trace, Steps (program base) start.cpu finish.cpu ∧
      callRuns start finish count trace ∧ count ≤ 82 ∧ callReference start finish ∧ callABI start finish := by
  obtain ⟨finish, count, trace, run⟩ := verified.terminates start entry
  obtain ⟨bounded, outcome, _, abi, _⟩ := verified.correct entry run
  have traced := run.2.2.2.2
  rw [placement] at traced
  exact ⟨finish, count, trace, local_reader_path traced, run, bounded, outcome, abi⟩

private def spanPointer (s : State) : State :=
  (s.writeReg64 .x0 (s.sp + 96#64)).advancePC

private def lengthPointer (s : State) : State :=
  (s.writeReg64 .x1 (s.sp + 112#64)).advancePC

/-- The two arguments to the local reader point to the separate Span and
Length stack slots. Neither instruction reads their previous contents. -/
theorem reader_arguments {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 48#64) :
    Steps (program base) s (lengthPointer (spanPointer s)) := by
  have span := stepAt (index := ⟨12, by decide⟩)
    (inst := .addSubImm .W64 .ADD .x0 .sp 96 false) loaded running pc (by decide +kernel)
  have spanEq : (program base).evalInst (.addSubImm .W64 .ADD .x0 .sp 96 false) s = spanPointer s := by
    simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, spanPointer,
      State.readReg, State.writeReg, State.readReg64,
      Snappy.FrameCompressSize.ARM64.model_add_result]
  rw [spanEq] at span
  have len : Step (program base) (spanPointer s) (lengthPointer (spanPointer s)) := by
    have next := stepAt (index := ⟨13, by decide⟩)
      (inst := .addSubImm .W64 .ADD .x1 .sp 112 false) (initial := spanPointer s)
      (by simpa [spanPointer, State.writeReg64, State.advancePC] using loaded)
      (by simpa [spanPointer, State.writeReg64, State.advancePC] using running)
      (by simp [spanPointer, State.writeReg64, State.advancePC, pc, BitVec.add_assoc])
      (by decide +kernel)
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, lengthPointer,
      State.readReg, State.writeReg, State.readReg64,
      Snappy.FrameCompressSize.ARM64.model_add_result] using next
  exact .step span (.step len (.refl _))

end Snappy.GetUncompressedLength.ARM64
