import Arm64.Trusted.ISA.Semantics
import SnappyModels.GetUncompressedLength
import SnappyProofs.ARM64Memory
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

instance : NeZero Image.arm64Words.length := ⟨by decide⟩

abbrev WrapperRow := Fin Image.arm64Words.length × State

structure PublicRow where
  site : Fin Image.arm64Words.length
  sp : Addr
  header : Option Addr
  output : Option Addr
  deriving DecidableEq

def publicRow (index : Fin Image.arm64Words.length) (sp header output : Addr) : PublicRow :=
  ⟨index, sp, if index.val = 8 ∨ index.val = 10 then some header else none,
    if index.val = 17 then some output else none⟩

def publicSchedule (sites : List (Fin Image.arm64Words.length)) (sp header output : Addr) : List PublicRow :=
  sites.map (fun site => publicRow site sp header output)

/-- The only register values from a wrapper step used to resolve its
addresses are SP, X0 at the header loads and X19 at the output store. -/
def projectRow (row : WrapperRow) : PublicRow :=
  let (index, s) := row
  publicRow index s.sp (s.readReg64 .x0) (s.readReg64 .x19)

/-- A segment of the wrapper's fetched execution with live state at each
wrapper instruction. The local reader has a separate certified path. -/
inductive WrapperSteps (base : Addr) : List WrapperRow → State → State → Prop
  | done (s : State) : WrapperSteps base [] s s
  | step {rows : List WrapperRow} {s t u : State} (index : Fin Image.arm64Words.length)
      (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val)) (takeStep : Step (program base) s t)
      (tail : WrapperSteps base rows t u) : WrapperSteps base ((index, s) :: rows) s u

theorem WrapperSteps.machine {base : Addr} {rows : List WrapperRow} {s t : State}
    (run : WrapperSteps base rows s t) : Steps (program base) s t := by
  induction run with
  | done => exact .refl _
  | step _ _ actual _ ih => exact .step actual ih

theorem WrapperSteps.append {base : Addr} {head tail : List WrapperRow} {s t u : State}
    (first : WrapperSteps base head s t) (rest : WrapperSteps base tail t u) :
    WrapperSteps base (head ++ tail) s u := by
  induction first with
  | done => exact rest
  | step index pc actual _ ih => exact .step index pc actual (ih rest)

/-- An eight-byte stack write leaves the fetched instruction image unchanged
when the stack grant and code image have disjoint bytes. -/
theorem preserves_image {base dest value : Addr} {memory : Memory}
    (loaded : HasImage base memory)
    (separate : ∀ index : Fin Image.arm64Words.length, ∀ i < 4, ∀ j < 8,
      base + BitVec.ofNat 64 (4 * index.val) + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 j) :
    HasImage base (memory.write64 dest value) := by
  intro index
  let pc := base + BitVec.ofNat 64 (4 * index.val)
  obtain ⟨aligned, executable, word⟩ := loaded index
  have h (i : Nat) (inWord : i < 4) :
      (memory.write64 dest value).cells (pc + BitVec.ofNat 64 i) =
        memory.cells (pc + BitVec.ofNat 64 i) :=
    SnappyProofs.ARM64Memory.write64_cells_outside memory dest _ value (separate index i inWord)
  have h0 : (memory.write64 dest value).cells pc = memory.cells pc := by
    simpa using h 0 (by decide)
  have h1 : (memory.write64 dest value).cells (pc + 1#64) = memory.cells (pc + 1#64) := h 1 (by decide)
  have h2 : (memory.write64 dest value).cells (pc + 2#64) = memory.cells (pc + 2#64) := h 2 (by decide)
  have h3 : (memory.write64 dest value).cells (pc + 3#64) = memory.cells (pc + 3#64) := h 3 (by decide)
  change pc.toNat % 4 = 0 ∧ (memory.write64 dest value).canExec pc 4 = true ∧
    (memory.write64 dest value).read32 pc = Image.arm64Words[index]
  refine ⟨aligned, ?_, ?_⟩
  · simpa only [SnappyProofs.ARM64Memory.write64_canExec] using executable
  · simpa [Memory.read32, Memory.read8, h0, h1, h2, h3] using word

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
    WrapperSteps base [(⟨16, by decide⟩, initial), (⟨17, by decide⟩, loadLocalLength initial)]
      initial (publishLength (loadLocalLength initial)) := by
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
  have storedPC : (loadLocalLength initial).pc = base + 68#64 := by
    simp [loadLocalLength, State.writeReg64, State.advancePC, pc, BitVec.add_assoc]
  exact .step _ pc load (.step _ storedPC store (.done _))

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

theorem establish_frame_pointer {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 4#64) :
    Step (program base) s ((s.writeReg64 .x29 s.sp).advancePC) := by
  have live := stepAt (index := ⟨1, by decide⟩)
    (inst := .addSubImm .W64 .ADD .x29 .sp 0 false) loaded running pc (by decide +kernel)
  simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg, State.readReg64, Snappy.FrameCompressSize.ARM64.model_add_result] using live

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

def pullPair (first second : Reg) (offset : Addr) (s : State) : State :=
  ((s.writeReg64 first (s.mem.read64 (s.sp + offset))).writeReg64 second
    (s.mem.read64 (s.sp + offset + 8#64))).advancePC

theorem restore_frame {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 92#64) (aligned : s.spAligned = true)
    (first : s.mem.canRead s.sp 8 = true) (second : s.mem.canRead (s.sp + 8#64) 8 = true) :
    Step (program base) s (((pullPair .x29 .lr 0 s).writeReg64 .sp (s.sp + 128#64))) := by
  have live := stepAt (index := ⟨23, by decide⟩)
    (inst := .ldp .W64 false .x29 .lr (.PostIndex .sp 128)) loaded running pc (by decide +kernel)
  simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg64, State.writeReg, State.advancePC, pullPair,
    Memory.readSized, MemWidth.bytes, aligned, first, second] using live

theorem return_from_wrapper {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 96#64) :
    Step (program base) s (s.setPC (s.readReg64 .lr)) := by
  have live := stepAt (index := ⟨24, by decide⟩) (inst := .ret .lr) loaded running pc (by decide +kernel)
  exact live

structure SaveSite where
  first : Reg
  second : Reg
  offset : Nat

def saveSites : List SaveSite :=
  [⟨.x19, .x20, 16⟩, ⟨.x21, .x22, 32⟩, ⟨.x23, .x24, 48⟩,
   ⟨.x25, .x26, 64⟩, ⟨.x27, .x28, 80⟩]

def SaveSite.save (site : SaveSite) (s : State) : State :=
  (s.setMem (savePair site.first site.second (s.sp + BitVec.ofNat 64 site.offset) s)).advancePC

def StackDisjointFromImage (base sp : Addr) : Prop :=
  ∀ index : Fin Image.arm64Words.length, ∀ i < 4, ∀ offset < 128,
    base + BitVec.ofNat 64 (4 * index.val) + BitVec.ofNat 64 i ≠ sp + BitVec.ofNat 64 offset

def StackWritable (m : Memory) (sp : Addr) : Prop :=
  ∀ offset : Nat, offset + 8 ≤ 128 → m.canWrite (sp + BitVec.ofNat 64 offset) 8 = true

def StackReadable (m : Memory) (sp : Addr) : Prop :=
  ∀ offset : Nat, offset + 8 ≤ 128 → m.canRead (sp + BitVec.ofNat 64 offset) 8 = true

private theorem store_saved_pair {base : Addr} {s : State} {index : Fin Image.arm64Words.length}
    (site : SaveSite) (inside : site.offset + 16 ≤ 128)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (instruction : decode Image.arm64Words[index] =
      some (.stp .W64 site.first site.second (.Offset .sp (BitVec.ofNat 64 site.offset))))
    (separate : StackDisjointFromImage base s.sp) (writable : StackWritable s.mem s.sp)
    (aligned : s.spAligned = true) :
    Step (program base) s (site.save s) ∧ HasImage base (site.save s).mem ∧ StackWritable (site.save s).mem s.sp := by
  let dest := s.sp + BitVec.ofNat 64 site.offset
  let low := s.mem.write64 dest (s.readReg64 site.first)
  have second : s.mem.canWrite (dest + 8#64) 8 = true := by
    simpa only [dest, BitVec.add_assoc, ← BitVec.ofNat_add] using writable (site.offset + 8) (by omega)
  have retires := stepAt loaded running pc instruction
  rw [store_pair _ _ _ _ _ aligned (writable _ (by omega)) second] at retires
  have lowImage : HasImage base low := by
    apply preserves_image loaded
    intro idx i hi j hj
    simpa only [dest, BitVec.add_assoc, ← BitVec.ofNat_add] using separate idx i hi (site.offset + j) (by omega)
  have highImage : HasImage base (low.write64 (dest + 8#64) (s.readReg64 site.second)) := by
    apply preserves_image lowImage
    intro idx i hi j hj
    simpa only [dest, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc] using
      separate idx i hi (site.offset + 8 + j) (by omega)
  refine ⟨retires, highImage, ?_⟩
  intro offset inBounds
  simpa only [SaveSite.save, savePair, State.advancePC, State.setMem, SnappyProofs.ARM64Memory.write64_canWrite]
    using writable offset inBounds

private theorem restore_saved_pair {base : Addr} {s : State} {index : Fin Image.arm64Words.length}
    (site : SaveSite) (inside : site.offset + 16 ≤ 128)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (instruction : decode Image.arm64Words[index] =
      some (.ldp .W64 false site.first site.second (.Offset .sp (BitVec.ofNat 64 site.offset))))
    (aligned : s.spAligned = true) (readable : StackReadable s.mem s.sp) :
    Step (program base) s (pullPair site.first site.second (BitVec.ofNat 64 site.offset) s) := by
  have first := readable site.offset (by omega)
  have second : s.mem.canRead (s.sp + BitVec.ofNat 64 site.offset + 8#64) 8 = true := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using readable (site.offset + 8) (by omega)
  have retires := stepAt loaded running pc instruction
  rw [restore_pair _ _ _ _ _ aligned first second] at retires
  exact retires

def savePreserved (s : State) : State :=
  saveSites.foldl (fun state site => site.save state) s

set_option maxHeartbeats 3500000 in
/-- X19 through X28 are saved in the five adjacent pairs of nonoverlapping
stack slots before the caller's arguments are read. -/
theorem save_preserved_registers {base : Addr} {s : State}
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 8#64)
    (aligned : s.spAligned = true) (separate : StackDisjointFromImage base s.sp)
    (writable : StackWritable s.mem s.sp) :
    ∃ rows, WrapperSteps base rows s (savePreserved s) ∧ rows.length = 5 ∧
      rows.map projectRow = publicSchedule [2, 3, 4, 5, 6] s.sp 0 0 ∧
      HasImage base (savePreserved s).mem := by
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
  obtain ⟨step1, image1, write1⟩ := store_saved_pair (index := ⟨2, by decide⟩) p1 (by decide)
    image running pc (by decide +kernel) separate writable aligned
  obtain ⟨step2, image2, write2⟩ := store_saved_pair (index := ⟨3, by decide⟩) p2 (by decide)
    image1 running at1 (by decide +kernel) separate write1 aligned
  obtain ⟨step3, image3, write3⟩ := store_saved_pair (index := ⟨4, by decide⟩) p3 (by decide)
    image2 running at2 (by decide +kernel) separate write2 aligned
  obtain ⟨step4, image4, write4⟩ := store_saved_pair (index := ⟨5, by decide⟩) p4 (by decide)
    image3 running at3 (by decide +kernel) separate write3 aligned
  obtain ⟨step5, image5, _⟩ := store_saved_pair (index := ⟨6, by decide⟩) p5 (by decide)
    image4 running at4 (by decide +kernel) separate write4 aligned
  exact ⟨_, .step ⟨2, by decide⟩ pc step1 (.step ⟨3, by decide⟩ at1 step2
    (.step ⟨4, by decide⟩ at2 step3 (.step ⟨5, by decide⟩ at3 step4
    (.step ⟨6, by decide⟩ at4 step5 (.done _))))), rfl, rfl, image5⟩

def SaveSite.restore (site : SaveSite) (s : State) : State :=
  pullPair site.first site.second (BitVec.ofNat 64 site.offset) s

def restorePreserved (s : State) : State :=
  saveSites.reverse.foldl (fun state site => site.restore state) s

set_option maxHeartbeats 3500000 in
/-- The five reverse-order restores perform the exact fetched pair loads
without changing stack memory or touching the result register. -/
theorem restore_preserved_registers {base : Addr} {s : State}
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 72#64)
    (aligned : s.spAligned = true) (readable : StackReadable s.mem s.sp) :
    ∃ rows, WrapperSteps base rows s (restorePreserved s) ∧ rows.length = 5 ∧
      rows.map projectRow = publicSchedule [18, 19, 20, 21, 22] s.sp 0 0 := by
  let p1 := saveSites[4]'(by decide)
  let p2 := saveSites[3]'(by decide)
  let p3 := saveSites[2]'(by decide)
  let p4 := saveSites[1]'(by decide)
  let p5 := saveSites[0]'(by decide)
  let s1 := p1.restore s
  let s2 := p2.restore s1
  let s3 := p3.restore s2
  let s4 := p4.restore s3
  have at1 : s1.pc = base + 76#64 := by simp [s1, SaveSite.restore, pullPair, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have at2 : s2.pc = base + 80#64 := by simp [s2, SaveSite.restore, pullPair, State.advancePC, State.writeReg64, at1, BitVec.add_assoc]
  have at3 : s3.pc = base + 84#64 := by simp [s3, SaveSite.restore, pullPair, State.advancePC, State.writeReg64, at2, BitVec.add_assoc]
  have at4 : s4.pc = base + 88#64 := by simp [s4, SaveSite.restore, pullPair, State.advancePC, State.writeReg64, at3, BitVec.add_assoc]
  have step1 := restore_saved_pair (index := ⟨18, by decide⟩) p1 (by decide)
    image running pc (by decide +kernel) aligned readable
  have step2 := restore_saved_pair (index := ⟨19, by decide⟩) p2 (by decide)
    (s := s1) image running at1 (by decide +kernel) aligned readable
  have step3 := restore_saved_pair (index := ⟨20, by decide⟩) p3 (by decide)
    (s := s2) image running at2 (by decide +kernel) aligned readable
  have step4 := restore_saved_pair (index := ⟨21, by decide⟩) p4 (by decide)
    (s := s3) image running at3 (by decide +kernel) aligned readable
  have step5 := restore_saved_pair (index := ⟨22, by decide⟩) p5 (by decide)
    (s := s4) image running at4 (by decide +kernel) aligned readable
  exact ⟨_, .step ⟨18, by decide⟩ pc step1 (.step ⟨19, by decide⟩ at1 step2
    (.step ⟨20, by decide⟩ at2 step3 (.step ⟨21, by decide⟩ at3 step4
    (.step ⟨22, by decide⟩ at4 step5 (.done _))))), rfl, rfl⟩

def stackBase (s : State) : Addr := s.sp - 128#64

def reservedState (s : State) : State :=
  ((s.setMem (savePair .x29 .lr (stackBase s) s)).writeReg64 .sp (stackBase s)).advancePC

def frameState (s : State) : State :=
  let entered := reservedState s
  (entered.writeReg64 .x29 entered.sp).advancePC

def prelude (s : State) : State := savePreserved (frameState s)

def preludePublic (s : State) : List PublicRow :=
  publicRow 0 s.sp 0 0 :: publicRow 1 (stackBase s) 0 0 ::
    publicSchedule [2, 3, 4, 5, 6] (stackBase s) 0 0

set_option maxHeartbeats 3500000 in
/-- The prologue builds the 128-byte stack frame with the saved caller link
and registers, leaving the executable mapping intact. -/
theorem replay_prelude {base : Addr} {s : State} (image : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base) (aligned : s.spAligned = true)
    (alignedFrame : ((stackBase s) &&& 15#64) = 0#64)
    (separate : StackDisjointFromImage base (stackBase s)) (writable : StackWritable s.mem (stackBase s)) :
    ∃ rows, WrapperSteps base rows s (prelude s) ∧ rows.length = 7 ∧
      rows.map projectRow = preludePublic s ∧ HasImage base (prelude s).mem := by
  have first : s.mem.canWrite (stackBase s) 8 = true := by simpa using writable 0 (by decide)
  have second := writable 8 (by decide)
  have enters : Step (program base) s (reservedState s) := reserve_frame image running pc aligned first second
  have low : HasImage base (s.mem.write64 (stackBase s) (s.readReg64 .x29)) := by
    apply preserves_image image
    intro index i hi j hj
    exact separate index i hi j (by omega)
  have high : HasImage base (reservedState s).mem := by
    apply preserves_image low
    intro index i hi j hj
    change base + BitVec.ofNat 64 (4 * index.val) + BitVec.ofNat 64 i ≠
      (stackBase s + 8#64) + BitVec.ofNat 64 j
    have sum : BitVec.ofNat 64 (8 + j) = 8#64 + BitVec.ofNat 64 j := BitVec.ofNat_add 8 j
    rw [BitVec.add_assoc (stackBase s), ← sum]
    exact separate index i hi (8 + j) (by omega)
  have enterPC : (reservedState s).pc = base + 4#64 := by simp [reservedState, State.advancePC, State.writeReg64, State.setMem, pc]
  have mark : Step (program base) (reservedState s) (frameState s) :=
    establish_frame_pointer high running enterPC
  have savePC : (frameState s).pc = base + 8#64 := by
    simp [frameState, State.advancePC, State.writeReg64, enterPC, BitVec.add_assoc]
  have staysWritable : StackWritable (frameState s).mem (frameState s).sp := by
    intro off within
    simpa only [frameState, reservedState, savePair, State.advancePC, State.writeReg64, State.setMem,
      SnappyProofs.ARM64Memory.write64_canWrite] using writable off within
  have frameAligned : (frameState s).spAligned = true := by
    simp [State.spAligned, frameState, reservedState, State.advancePC, State.writeReg64, alignedFrame]
  obtain ⟨rows, saves, size, shape, loaded⟩ := save_preserved_registers (s := frameState s)
    high running savePC frameAligned separate staysWritable
  have startPC : s.pc = base + BitVec.ofNat 64 (4 * (0 : Nat)) := by simpa using pc
  refine ⟨_, .step ⟨0, by decide⟩ startPC enters (.step ⟨1, by decide⟩ enterPC mark saves),
    by simp [size], ?_, loaded⟩
  change publicRow 0 s.sp 0 0 :: publicRow 1 (stackBase s) 0 0 :: rows.map projectRow = preludePublic s
  rw [shape]
  rfl

def restoredState (s : State) : State :=
  let registers := restorePreserved s
  (pullPair .x29 .lr 0 registers).writeReg64 .sp (registers.sp + 128#64)

def epilogue (s : State) : State :=
  let restored := restoredState s
  restored.setPC (restored.readReg64 .lr)

def epiloguePublic (sp : Addr) : List PublicRow :=
  publicSchedule [18, 19, 20, 21, 22, 23] sp 0 0 ++ [publicRow 24 (sp + 128#64) 0 0]

theorem append_steps {p : Program} {a b c : State}
    (first : Steps p a b) (rest : Steps p b c) : Steps p a c := by
  induction first with
  | refl => exact rest
  | step head _ ih => exact .step head (ih rest)

set_option maxHeartbeats 3500000 in
/-- Restore the saved register pairs, free the frame and branch to the saved
caller link. -/
theorem replay_epilogue {base : Addr} {s : State} (image : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 72#64) (aligned : s.spAligned = true)
    (readable : StackReadable s.mem s.sp) :
    ∃ rows, WrapperSteps base rows s (epilogue s) ∧ rows.length = 7 ∧
      rows.map projectRow = epiloguePublic s.sp := by
  let registers := restorePreserved s
  obtain ⟨rows, restores, size, shape⟩ := restore_preserved_registers image running pc aligned readable
  have loadPC : registers.pc = base + 92#64 := by
    simp [registers, restorePreserved, saveSites, SaveSite.restore, pullPair, State.writeReg64,
      State.advancePC, pc, BitVec.add_assoc]
  have low : s.mem.canRead s.sp 8 = true := by simpa using readable 0 (by decide)
  have high := readable 8 (by decide)
  have pop : Step (program base) registers (restoredState s) :=
    restore_frame (s := registers) image running loadPC aligned low high
  have returnPC : (restoredState s).pc = base + 96#64 := by
    change registers.pc + 4#64 = base + 96#64
    simp [loadPC, BitVec.add_assoc]
  have branch : Step (program base) (restoredState s) (epilogue s) :=
    return_from_wrapper (s := restoredState s) image running returnPC
  have last : WrapperSteps base [(⟨23, by decide⟩, registers), (⟨24, by decide⟩, restoredState s)]
      registers (epilogue s) :=
    .step _ loadPC pop (.step _ returnPC branch (.done _))
  refine ⟨_, restores.append last, by simp [size], ?_⟩
  rw [List.map_append, shape]
  rfl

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
theorem local_reader_step {base : Addr} {s t : State}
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
    WrapperSteps base [(⟨12, by decide⟩, s), (⟨13, by decide⟩, spanPointer s)]
      s (lengthPointer (spanPointer s)) := by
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
  have nextPC : (spanPointer s).pc = base + 52#64 := by
    simp [spanPointer, State.writeReg64, State.advancePC, pc, BitVec.add_assoc]
  exact .step _ pc span (.step _ nextPC len (.done _))

/-- X19 holds the caller's output pointer across the local reader call. -/
theorem capture_output {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 28#64) :
    Step (program base) s ((s.writeReg64 .x19 (s.readReg64 .x1)).advancePC) := by
  have live := stepAt (index := ⟨7, by decide⟩)
    (inst := .logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0) loaded running pc (by decide +kernel)
  simpa [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.readReg, State.writeReg, State.readReg64] using live

/-- Both header loads use X0 with a fixed offset, leaving the input descriptor
and all other memory untouched. -/
theorem header_load {base : Addr} {s : State} {index : Fin Image.arm64Words.length}
    (target : Reg) (offset : Addr) (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (decoded : decode Image.arm64Words[index] = some (.ldr .W64 .X64 false target (.Offset .x0 offset)))
    (readable : s.mem.canRead (s.readReg64 .x0 + offset) 8 = true) :
    Step (program base) s
      ((s.writeReg64 target (s.mem.read64 (s.readReg64 .x0 + offset))).advancePC) := by
  have live := stepAt loaded running pc decoded
  change s.mem.canRead (s.regs.read 0#5 + offset) 8 = true at readable
  simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, State.readReg64, State.writeReg,
    Memory.readSized, MemWidth.bytes, readable] using live

theorem payload_address {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 36#64) :
    Step (program base) s ((s.writeReg64 .x9 (s.readReg64 .x0 + s.readReg64 .x9)).advancePC) := by
  have live := stepAt (index := ⟨9, by decide⟩)
    (inst := .addSubShift .W64 .ADD .x9 .x0 .x9 .LSL 0) loaded running pc (by decide +kernel)
  simpa [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, Snappy.FrameCompressSize.ARM64.model_add_result] using live

theorem save_local_span {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 44#64)
    (aligned : s.spAligned = true) (first : s.mem.canWrite (s.sp + 96#64) 8 = true)
    (second : s.mem.canWrite (s.sp + 96#64 + 8#64) 8 = true) :
    Step (program base) s ((s.setMem (savePair .x9 .x10 (s.sp + 96#64) s)).advancePC) := by
  have live := stepAt (index := ⟨11, by decide⟩)
    (inst := .stp .W64 .x9 .x10 (.Offset .sp 96#64)) loaded running pc (by decide +kernel)
  rw [store_pair (program base) s .x9 .x10 96#64 aligned first second] at live
  exact live

def makeSpan (s : State) : State :=
  let payload := s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 8#64)
  let count := s.mem.read64 (s.readReg64 .x0 + 16#64)
  let regs := ((s.writeReg64 .x19 (s.readReg64 .x1)).writeReg64 .x9 payload).writeReg64 .x10 count
  (regs.setMem ((s.mem.write64 (s.sp + 96#64) payload).write64 (s.sp + 104#64) count)).setPC
    (s.pc + 20#64)

/-- Machine execution constructs the local Span from the two caller header
fields, preserving the output address in X19. -/
theorem make_span_steps {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 28#64)
    (offset : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (count : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true)
    (aligned : s.spAligned = true) (first : s.mem.canWrite (s.sp + 96#64) 8 = true)
    (second : s.mem.canWrite (s.sp + 104#64) 8 = true) :
    ∃ rows, WrapperSteps base rows s (makeSpan s) ∧ rows.length = 5 ∧
      rows.map projectRow = publicSchedule [7, 8, 9, 10, 11] s.sp (s.readReg64 .x0) 0 := by
  let s1 := (s.writeReg64 .x19 (s.readReg64 .x1)).advancePC
  let s2 := (s1.writeReg64 .x9 (s1.mem.read64 (s1.readReg64 .x0 + 8#64))).advancePC
  let s3 := (s2.writeReg64 .x9 (s2.readReg64 .x0 + s2.readReg64 .x9)).advancePC
  let s4 := (s3.writeReg64 .x10 (s3.mem.read64 (s3.readReg64 .x0 + 16#64))).advancePC
  have at1 : s1.pc = base + 32#64 := by simp [s1, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have at2 : s2.pc = base + 36#64 := by simp [s2, State.advancePC, State.writeReg64, at1, BitVec.add_assoc]
  have at3 : s3.pc = base + 40#64 := by simp [s3, State.advancePC, State.writeReg64, at2, BitVec.add_assoc]
  have at4 : s4.pc = base + 44#64 := by simp [s4, State.advancePC, State.writeReg64, at3, BitVec.add_assoc]
  have step1 : Step (program base) s s1 := capture_output loaded running pc
  have step2 : Step (program base) s1 s2 :=
    header_load (index := ⟨8, by decide⟩) .x9 8#64 loaded running
      (by simp [s1, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]) (by decide +kernel) offset
  have step3 : Step (program base) s2 s3 :=
    payload_address loaded running
      (by simp [s2, s1, State.advancePC, State.writeReg64, pc, BitVec.add_assoc])
  have step4 : Step (program base) s3 s4 :=
    header_load (index := ⟨10, by decide⟩) .x10 16#64 loaded running
      (by simp [s3, s2, s1, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]) (by decide +kernel) count
  have granted : s4.mem.canWrite (s4.sp + 96#64 + 8#64) 8 = true := by
    change s.mem.canWrite (s.sp + 96#64 + 8#64) 8 = true
    rw [BitVec.add_assoc, show 96#64 + 8#64 = 104#64 by rfl]
    exact second
  have step5 := save_local_span (s := s4) loaded running
    (by simp [s4, s3, s2, s1, State.advancePC, State.writeReg64, pc, BitVec.add_assoc])
    aligned first granted
  have result : (s4.setMem (savePair .x9 .x10 (s4.sp + 96#64) s4)).advancePC = makeSpan s := by
    simp [makeSpan, savePair, s4, s3, s2, s1, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, State.setMem, State.setPC,
      State.advancePC, BitVec.add_assoc]
    funext index
    by_cases temp : index = 9#5 <;> simp [temp]
  rw [result] at step5
  exact ⟨_, .step ⟨7, by decide⟩ pc step1 (.step ⟨8, by decide⟩ at1 step2
    (.step ⟨9, by decide⟩ at2 step3 (.step ⟨10, by decide⟩ at3 step4
    (.step ⟨11, by decide⟩ at4 step5 (.done _))))), rfl, rfl⟩

theorem prelude_placement (s : State) :
    (prelude s).sp = stackBase s ∧ (prelude s).pc = s.pc + 28#64 ∧
      (prelude s).status = s.status ∧ (prelude s).readReg64 .x0 = s.readReg64 .x0 ∧
      (prelude s).readReg64 .x1 = s.readReg64 .x1 := by
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  simp [prelude, savePreserved, saveSites, SaveSite.save, frameState, reservedState, State.advancePC,
    State.writeReg64, State.setMem, BitVec.add_assoc]

theorem local_span_layout (s : State) :
    (makeSpan s).mem.read64 (s.sp + 96#64) =
      s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 8#64) ∧
    (makeSpan s).mem.read64 (s.sp + 104#64) = s.mem.read64 (s.readReg64 .x0 + 16#64) := by
  let payload := s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 8#64)
  let length := s.mem.read64 (s.readReg64 .x0 + 16#64)
  let low := s.mem.write64 (s.sp + 96#64) payload
  let both := low.write64 (s.sp + 104#64) length
  change both.read64 (s.sp + 96#64) = payload ∧ both.read64 (s.sp + 104#64) = length
  refine ⟨?_, SnappyProofs.ARM64Memory.write64_read64_same low _ _⟩
  have reads := SnappyProofs.ARM64Memory.write64_read64_slot low s.sp length 96 104
    (by decide) (by decide) (by decide) (by decide)
  rw [ite_eq_right (by decide : 96 ≠ 104)] at reads
  exact reads.trans (SnappyProofs.ARM64Memory.write64_read64_same s.mem _ _)

def preparedReader (s : State) : State := lengthPointer (spanPointer (makeSpan s))

def calledReader (base : Addr) (s : State) : State :=
  ((preparedReader s).writeReg64 .lr (base + 60#64)).setPC (base + readerDelta)

set_option maxRecDepth 32768 in
theorem called_reader_registers (base : Addr) (s : State) :
    (calledReader base s).readReg64 .x0 = s.sp + 96#64 ∧
    (calledReader base s).readReg64 .x1 = s.sp + 112#64 ∧
    (calledReader base s).readReg64 .x19 = s.readReg64 .x1 ∧
    (calledReader base s).readReg64 .lr = base + 60#64 ∧
    (calledReader base s).sp = s.sp ∧ (calledReader base s).mem = (makeSpan s).mem := by
  simp [calledReader, preparedReader, lengthPointer, spanPointer, makeSpan, State.writeReg64,
    State.readReg64, RegFile.write, RegFile.read, State.setPC, State.setMem, State.advancePC]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
/-- Populate the stack Span, pass the two local addresses and execute the
linked call to the length reader. -/
theorem replay_prepare_reader {base : Addr} {s : State} (image : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 28#64)
    (aligned : s.spAligned = true) (writable : StackWritable s.mem s.sp)
    (offset : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (count : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true)
    (separate : StackDisjointFromImage base s.sp) :
    ∃ rows, WrapperSteps base rows s (calledReader base s) ∧ rows.length = 8 ∧
      rows.map projectRow = publicSchedule [7, 8, 9, 10, 11, 12, 13, 14] s.sp (s.readReg64 .x0) 0 ∧
      HasImage base (calledReader base s).mem := by
  obtain ⟨rows, initializes, size, shape⟩ := make_span_steps image running pc offset count aligned
    (writable 96 (by decide)) (writable 104 (by decide))
  let payload := s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 8#64)
  let length := s.mem.read64 (s.readReg64 .x0 + 16#64)
  have imageLow : HasImage base (s.mem.write64 (s.sp + 96#64) payload) := by
    apply preserves_image image
    intro i j hj k hk
    rw [BitVec.add_assoc s.sp, ← show BitVec.ofNat 64 (96 + k) = 96#64 + BitVec.ofNat 64 k from BitVec.ofNat_add 96 k]
    exact separate i j hj (96 + k) (by omega)
  have imageSpan : HasImage base (makeSpan s).mem := by
    change HasImage base ((s.mem.write64 (s.sp + 96#64) payload).write64 (s.sp + 104#64) length)
    apply preserves_image imageLow
    intro i j hj k hk
    rw [BitVec.add_assoc s.sp, ← show BitVec.ofNat 64 (104 + k) = 104#64 + BitVec.ofNat 64 k from BitVec.ofNat_add 104 k]
    exact separate i j hj (104 + k) (by omega)
  have argumentsPC : (makeSpan s).pc = base + 48#64 := by
    change s.pc + 20#64 = base + 48#64
    simp [pc, BitVec.add_assoc]
  have arguments := reader_arguments (s := makeSpan s) imageSpan running argumentsPC
  have callPC : (preparedReader s).pc = base + 56#64 := by
    change (makeSpan s).pc + 4#64 + 4#64 = base + 56#64
    simp [argumentsPC, BitVec.add_assoc]
  have calls : Step (program base) (preparedReader s) (calledReader base s) :=
    reader_call (initial := preparedReader s) imageSpan running callPC
  have jump : WrapperSteps base [(⟨14, by decide⟩, preparedReader s)]
      (preparedReader s) (calledReader base s) := .step _ callPC calls (.done _)
  refine ⟨_, initializes.append (arguments.append jump), by simp [size], ?_, imageSpan⟩
  rw [List.map_append, shape]
  rfl

end Snappy.GetUncompressedLength.ARM64
