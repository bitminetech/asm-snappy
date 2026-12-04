import SnappyProofs.Uncompress.ARM64Stack
import SnappyProofs.Uncompress.ARM64Capacity

namespace Snappy.Uncompress.ARM64

open Arm64
open SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (savePair)

def OutputCodeSeparate (base output : Addr) : Prop :=
  ∀ (site : Fin Image.arm64Words.length) lane, lane < 4 → ∀ offset < 16,
    base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠ output + BitVec.ofNat 64 offset

def loadResultCount (s : State) : State :=
  (s.writeReg64 (.gpr 4) (s.mem.read64 (s.sp + 120#64))).advancePC

def writeRegImm (s : State) (reg : Reg) (imm : BitVec 16) : State :=
  (s.writeReg64 reg (imm.zeroExtend 64)).advancePC

def published (s : State) : State :=
  (s.setMem (savePair (.gpr 5) (.gpr 4) (s.readReg64 .x19 + 8#64) s)).advancePC

def countResult (base : Addr) (s : State) : State :=
  (writeRegImm (published (writeRegImm (loadResultCount s) (.gpr 5) 24)) .x0 0).setPC (restoreEntry base)

private theorem local_count_effect (base : Addr) (s : State)
    (aligned : s.spAligned = true) (readable : s.mem.canRead (s.sp + 120#64) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr 4) (.Offset .sp 120)) s = loadResultCount s := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg, Memory.readSized, MemWidth.bytes, loadResultCount,
    aligned, readable]

private theorem move_effect (base : Addr) (s : State) (reg : Reg) (imm : BitVec 16) :
    (program base).evalInst (.moveWide .W64 .MOVZ reg imm 0) s = writeRegImm s reg imm := by
  simp [Program.evalInst, execInstWithSvc, execMoveWide, writeRegImm, State.writeReg]

private theorem store_effect (base : Addr) (s : State)
    (low : s.mem.canWrite (s.readReg64 .x19 + 8#64) 8 = true)
    (high : s.mem.canWrite (s.readReg64 .x19 + 8#64 + 8#64) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 5) (.gpr 4) (.Offset .x19 8)) s = published s := by
  change s.mem.canWrite (s.regs.read 19#5 + 8#64) 8 = true at low
  change s.mem.canWrite (s.regs.read 19#5 + 8#64 + 8#64) 8 = true at high
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, Memory.writeSized, MemWidth.bytes, published, savePair, low, high]

private theorem keeps_image {base : Addr} {s : State} (image : Loaded base s.mem)
    (separate : OutputCodeSeparate base (s.readReg64 .x19 + 8#64)) :
    Loaded base (published s).mem := by
  let output := s.readReg64 .x19 + 8#64
  let m1 := s.mem.write64 output (s.readReg64 (.gpr 5))
  let m2 := m1.write64 (output + 8#64) (s.readReg64 (.gpr 4))
  have perm (a : Addr) : m2.perm a = s.mem.perm a :=
    (write64_perm m1 _ a _).trans (write64_perm s.mem _ a _)
  refine loaded_of_cells (next := m2) image perm ?_
  intro site lane valid
  let pc := base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane
  have first : m1.cells pc = s.mem.cells pc :=
    write64_cells_outside s.mem output pc _ (fun i hi => separate site lane valid i (by omega))
  have second : m2.cells pc = m1.cells pc := by
    apply write64_cells_outside m1 (output + 8#64) pc
    intro i hi
    have address : (output + 8#64) + BitVec.ofNat 64 i = output + BitVec.ofNat 64 (8 + i) :=
      (BitVec.add_assoc output 8#64 _).trans (congrArg (output + ·) (BitVec.ofNat_add 8 i).symm)
    rw [address]
    exact separate site lane valid (8 + i) (by omega)
  exact second.trans first

set_option maxHeartbeats 3500000 in
theorem publish_result_shape {base : Addr} {view : WrapperAddresses} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 128#64) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 120#64) 8 = true)
    (low : s.mem.canWrite (s.readReg64 .x19 + 8#64) 8 = true)
    (high : s.mem.canWrite (s.readReg64 .x19 + 8#64 + 8#64) 8 = true)
    (separate : OutputCodeSeparate base (s.readReg64 .x19 + 8#64))
    (frame : s.sp = view.frame) (output : s.readReg64 .x19 = view.output) :
    Shaped base view [32, 33, 34, 35, 36] s (countResult base s) ∧
      Loaded base (countResult base s).mem := by
  let s1 := loadResultCount s
  let s2 := writeRegImm s1 (.gpr 5) 24
  let s3 := published s2
  let s4 := writeRegImm s3 .x0 0
  have at1 : s1.pc = base + 132#64 := by
    simp [s1, loadResultCount, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have at2 : s2.pc = base + 136#64 := by
    simp [s2, writeRegImm, State.advancePC, State.writeReg64, at1, BitVec.add_assoc]
  have at3 : s3.pc = base + 140#64 := by
    simp [s3, published, State.advancePC, State.setMem, at2, BitVec.add_assoc]
  have at4 : s4.pc = base + 144#64 := by
    simp [s4, writeRegImm, State.advancePC, State.writeReg64, at3, BitVec.add_assoc]
  have step1 := Shaped.one (view := view) ⟨32, by decide⟩ pc (by decide +kernel) image running
    (local_count_effect base s aligned readable)
    (by intro op member; simp [memoryOperands] at member; subst op; exact frame)
  have step2 := Shaped.one (view := view) ⟨33, by decide⟩ at1 (by decide +kernel) image running
    (move_effect base s1 (.gpr 5) 24) (by simp [memoryOperands])
  have keepBase : s2.readReg64 .x19 = s.readReg64 .x19 := by
    simp [s2, s1, writeRegImm, loadResultCount, State.advancePC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write]
  have canWriteLow : s2.mem.canWrite (s2.readReg64 .x19 + 8#64) 8 = true := by
    rw [keepBase]
    exact low
  have canWriteHigh : s2.mem.canWrite (s2.readReg64 .x19 + 8#64 + 8#64) 8 = true := by
    rw [keepBase]
    exact high
  have step3 := Shaped.one (view := view) (s := s2) ⟨34, by decide⟩ at2 (by decide +kernel) image running
    (store_effect base s2 canWriteLow canWriteHigh)
    (by intro op member; simp [memoryOperands] at member; rcases member with rfl | rfl <;> exact keepBase.trans output)
  have kept : Loaded base s3.mem := keeps_image (s := s2) image (by rwa [keepBase])
  have step4 := Shaped.one (view := view) ⟨35, by decide⟩ at3 (by decide +kernel) kept running
    (move_effect base s3 .x0 0) (by simp [memoryOperands])
  have tail : (program base).evalInst (.b 8) s4 = s4.setPC (restoreEntry base) := by
    simp [Program.evalInst, execInstWithSvc, at4, restoreEntry, BitVec.add_assoc]
  have step5 := Shaped.one (view := view) ⟨36, by decide⟩ at4 (by decide +kernel) kept running tail (by simp [memoryOperands])
  exact ⟨ step1.append (step2.append (step3.append (step4.append step5))), kept⟩

theorem publish_result {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 128#64) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 120#64) 8 = true)
    (low : s.mem.canWrite (s.readReg64 .x19 + 8#64) 8 = true)
    (high : s.mem.canWrite (s.readReg64 .x19 + 8#64 + 8#64) 8 = true)
    (separate : OutputCodeSeparate base (s.readReg64 .x19 + 8#64)) :
    ∃ events, WrapperSteps base 5 events s (countResult base s) ∧ Loaded base (countResult base s).mem := by
  obtain ⟨shaped, loaded⟩ := publish_result_shape (view := ⟨0, s.sp, 0, s.readReg64 .x19⟩)
    image running pc aligned readable low high separate rfl rfl
  exact ⟨_, shaped, loaded⟩

theorem refuse_size_shape {base : Addr} {view : WrapperAddresses} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = sizeRefusal base) :
    Shaped base view [37] s (writeRegImm s .x0 1) :=
  Shaped.one ⟨37, by decide⟩ pc (by decide +kernel) image running
    (move_effect base s .x0 1) (by simp [memoryOperands])

theorem refuse_size {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = sizeRefusal base) :
    ∃ events, WrapperSteps base 1 events s (writeRegImm s .x0 1) :=
  ⟨_, WrapperSteps.oneAs ⟨37, by decide⟩ pc (by decide +kernel) image running (move_effect base s .x0 1)⟩

theorem count_result_mem (base : Addr) (s : State) :
    (countResult base s).mem = (s.mem.write64 (s.readReg64 .x19 + 8#64) 24).write64
      (s.readReg64 .x19 + 16#64) (s.mem.read64 (s.sp + 120#64)) := by
  simp [countResult, loadResultCount, writeRegImm, published, savePair, State.setPC,
    State.setMem, State.writeReg64, State.readReg64, State.advancePC, RegFile.write,
    RegFile.read, BitVec.add_assoc]

theorem count_result_registers (base : Addr) (s : State) :
    (countResult base s).pc = restoreEntry base ∧ (countResult base s).sp = s.sp ∧
    (countResult base s).readReg64 .x0 = 0#64 ∧ (countResult base s).status = s.status := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Snappy.Uncompress.ARM64
