import Arm64.Trusted.ISA.Semantics
import SnappyModels.FrameUncompress

namespace Snappy.FrameUncompress.ARM64

open Arm64

set_option maxRecDepth 20000

abbrev Addr := BitVec 64
abbrev Site := Fin Image.arm64Words.length

def readerBase (base : Addr) : Addr := base - 2608
def blockBase (base : Addr) : Addr := base - 2512
def crcBase (base : Addr) : Addr := base - 2128

/-- Use the architectural evaluator shared with the linked CRC routine.
Every fetched instruction in the wrapper and its callees is an ordinary instruction. -/
def program (base : Addr) : Program := .ofWords base Image.arm64Words

def address (base : Addr) (site : Site) : Addr :=
  base + BitVec.ofNat 64 (4 * site.val)

def Loaded (base : Addr) (memory : Memory) : Prop :=
  ∀ site : Site, (address base site).toNat % 4 = 0 ∧ memory.canExec (address base site) 4 = true ∧
    memory.read32 (address base site) = Image.arm64Words[site]

def decoded (site : Site) : Option Instr := decode Image.arm64Words[site]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem all_decode : ∀ site, (decoded site).isSome = true := by decide +kernel

theorem fetch {base : Addr} {memory : Memory} (image : Loaded base memory) (site : Site) :
    (program base).fetchMem memory (address base site) = decoded site := by
  obtain ⟨aligned, executable, bytes⟩ := image site
  unfold Program.fetchMem
  simp only [show (program base).externAt? (address base site) = none from rfl,
    Option.isSome_none, Bool.false_eq_true, ite_false]
  rw [ite_eq_right (fun neq => neq aligned), executable]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bytes, decoded]

theorem stepAt {base : Addr} {state : State} {instruction : Instr}
    (image : Loaded base state.mem) (running : state.status = .Running)
    (site : Site) (pc : state.pc = address base site) (expected : decoded site = some instruction) :
    Step (program base) state ((program base).evalInst instruction state) := by
  refine .exec running ?_
  rw [pc, fetch image site, expected]

private theorem call {base : Addr} {state : State} (image : Loaded base state.mem) (running : state.status = .Running)
    (site : Site) (pc : state.pc = address base site) (delta : Addr) (loaded : decoded site = some (.bl delta)) :
    Step (program base) state
      ((state.writeReg64 .lr (address base site + 4)).setPC (address base site + delta)) := by
  have step := stepAt image running site pc loaded
  simpa [Program.evalInst, execInstWithSvc, pc] using step

theorem callReader {base : Addr} {state : State} (image : Loaded base state.mem) (running : state.status = .Running)
    (pc : state.pc = base + 296) :
    Step (program base) state ((state.writeReg64 .lr (base + 300)).setPC (readerBase base)) := by
  have step := call image running ⟨74, by decide⟩ pc (-2904) (by decide +kernel)
  simpa only [address, readerBase, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    show (BitVec.ofNat 64 (4 * 74)) + 4 = 300 by decide +kernel,
    show (BitVec.ofNat 64 (4 * 74)) + -2904 = -2608 by decide +kernel] using step

theorem callBlock {base : Addr} {state : State} (image : Loaded base state.mem) (running : state.status = .Running)
    (pc : state.pc = base + 360) :
    Step (program base) state ((state.writeReg64 .lr (base + 364)).setPC (blockBase base)) := by
  have step := call image running ⟨90, by decide⟩ pc (-2872) (by decide +kernel)
  simpa only [address, blockBase, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    show (BitVec.ofNat 64 (4 * 90)) + 4 = 364 by decide +kernel,
    show (BitVec.ofNat 64 (4 * 90)) + -2872 = -2512 by decide +kernel] using step

theorem callChecksum {base : Addr} {state : State} (image : Loaded base state.mem) (running : state.status = .Running)
    (pc : state.pc = base + 376) :
    Step (program base) state ((state.writeReg64 .lr (base + 380)).setPC (crcBase base)) := by
  have step := call image running ⟨94, by decide⟩ pc (-2504) (by decide +kernel)
  simpa only [address, crcBase, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    show (BitVec.ofNat 64 (4 * 94)) + 4 = 380 by decide +kernel,
    show (BitVec.ofNat 64 (4 * 94)) + -2504 = -2128 by decide +kernel] using step

end Snappy.FrameUncompress.ARM64
