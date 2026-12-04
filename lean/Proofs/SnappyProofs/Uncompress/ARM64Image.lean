import Arm64.Trusted.ISA.Semantics
import SnappyModels.Uncompress
import SnappyProofs.ARM64Memory

namespace Snappy.Uncompress.ARM64

open Arm64

abbrev Addr := BitVec 64

def readerBase (base : Addr) : Addr := base - 1872
def blockBase (base : Addr) : Addr := base - 1776
def program (base : Addr) : Program := .ofWords base Image.arm64Words [] noSyscalls

def Loaded (base : Addr) (memory : Memory) : Prop :=
  ∀ index : Fin Image.arm64Words.length,
    let pc := base + BitVec.ofNat 64 (4 * index.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = Image.arm64Words[index]

def decoded (index : Fin Image.arm64Words.length) : Option Instr := decode Image.arm64Words[index]

theorem all_decode : ∀ index, (decoded index).isSome = true := by decide +kernel

theorem fetch {base : Addr} {memory : Memory} (image : Loaded base memory)
    (index : Fin Image.arm64Words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * index.val)) = decoded index := by
  obtain ⟨aligned, executable, bytes⟩ := image index
  unfold Program.fetchMem
  simp only [show (program base).externAt? (base + BitVec.ofNat 64 (4 * index.val)) = none from rfl,
    Option.isSome_none, Bool.false_eq_true, ite_false]
  rw [ite_eq_right (fun neq => neq aligned), executable]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bytes, decoded]

theorem stepAt {base : Addr} {state : State} {instruction : Instr}
    (image : Loaded base state.mem) (running : state.status = .Running)
    (index : Fin Image.arm64Words.length) (pc : state.pc = base + BitVec.ofNat 64 (4 * index.val))
    (expected : decoded index = some instruction) :
    Step (program base) state ((program base).evalInst instruction state) := by
  refine .exec running ?_
  rw [pc, fetch image index, expected]

private theorem branch_link (base : Addr) (state : State) (offset delta : Addr)
    (pc : state.pc = base + offset) :
    (program base).evalInst (.bl delta) state =
      (state.writeReg64 .lr (base + (offset + 4))).setPC (base + (offset + delta)) := by
  simp [Program.evalInst, execInstWithSvc, pc, BitVec.add_assoc]

theorem enterReader {base : Addr} {state : State} (image : Loaded base state.mem)
    (running : state.status = .Running) (pc : state.pc = base + 56) :
    Step (program base) state ((state.writeReg64 .lr (base + 60)).setPC (readerBase base)) := by
  have actual := stepAt (instruction := .bl (-1928)) image running ⟨14, by decide⟩ pc (by decide +kernel)
  rw [branch_link base state 56 (-1928) pc] at actual
  simpa only [readerBase, BitVec.sub_eq_add_neg,
    show (56 : Addr) + 4 = 60 by decide +kernel,
    show (56 : Addr) + -1928 = -1872 by decide +kernel] using actual

theorem enterBlock {base : Addr} {state : State} (image : Loaded base state.mem)
    (running : state.status = .Running) (pc : state.pc = base + 120) :
    Step (program base) state ((state.writeReg64 .lr (base + 124)).setPC (blockBase base)) := by
  have actual := stepAt (instruction := .bl (-1896)) image running ⟨30, by decide⟩ pc (by decide +kernel)
  rw [branch_link base state 120 (-1896) pc] at actual
  simpa only [blockBase, BitVec.sub_eq_add_neg,
    show (120 : Addr) + 4 = 124 by decide +kernel,
    show (120 : Addr) + -1896 = -1776 by decide +kernel] using actual

end Snappy.Uncompress.ARM64
