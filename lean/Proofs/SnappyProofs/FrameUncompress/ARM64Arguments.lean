import SnappyProofs.FrameUncompress.ARM64Stack

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.FrameCompressSize.ARM64 (model_add_result)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem WrapperSteps.one {base : Addr} {s final : State} {instruction : Instr}
    (site : Site) (pc : s.pc = address base site) (checked : decoded site = some instruction)
    (image : Loaded base s.mem) (running : s.status = .Running)
    (effect : (program base).evalInst instruction s = final) :
    WrapperSteps base [(site, s)] s final := by
  have fetched := stepAt image running site pc checked
  rw [effect] at fetched
  exact .step site pc image fetched (.done _)

theorem loadWord (base : Addr) (s : State) (src dst : BitVec 5) (offset : Addr)
    (permission : s.mem.canRead (s.readReg64 (.gpr src) + offset) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) offset)) s =
      (s.writeReg64 (.gpr dst) (s.mem.read64 (s.readReg64 (.gpr src) + offset))).advancePC := by
  simp [State.readReg64] at permission
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg, Memory.readSized, MemWidth.bytes, permission]

theorem addRegister (base : Addr) (s : State) (dst first second : Reg) :
    (program base).evalInst (.addSubShift .W64 .ADD dst first second .LSL 0) s =
      (s.writeReg64 dst (s.readReg64 first + s.readReg64 second)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.writeReg, model_add_result]

theorem moveRegister (base : Addr) (s : State) (dst src : Reg) :
    (program base).evalInst (.logicalShift .W64 .ORR dst .xzr src .LSL 0) s =
      (s.writeReg64 dst (s.readReg64 src)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical,
    shiftVal, shift64, State.readReg, State.writeReg, State.readReg64]

def captureArguments (s : State) : State :=
  let input := s.readReg64 .x0
  let length := s.readReg64 .x1
  let output := s.readReg64 .x2
  let consumed := s.readReg64 .x3
  let offset := s.mem.read64 (input + 8#64)
  let count := s.mem.read64 (input + 16#64)
  let need := s.mem.read64 length
  let capacity := s.mem.read64 output
  let v := (s.writeReg64 .x9 capacity).writeReg64 .x19 (input + offset)
  let v := (v.writeReg64 .x20 count).writeReg64 .x21 need
  let v := (v.writeReg64 .x22 output).writeReg64 .x23 consumed
  v.setPC (s.pc + 28#64)

structure InputReads (s : State) : Prop where
  offset : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true
  count : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true
  length : s.mem.canRead (s.readReg64 .x1) 8 = true
  capacity : s.mem.canRead (s.readReg64 .x2) 8 = true

/-- Capture the public descriptor words in the registers used by the capacity
test and the chunk loop. -/
def captureRows (s : State) : List Row :=
  let a := (s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x0 + 8#64))).advancePC
  let b := (a.writeReg64 .x19 (a.readReg64 .x0 + a.readReg64 .x9)).advancePC
  let c := (b.writeReg64 .x20 (b.mem.read64 (b.readReg64 .x0 + 16#64))).advancePC
  let d := (c.writeReg64 .x21 (c.mem.read64 (c.readReg64 .x1 + 0#64))).advancePC
  let e := (d.writeReg64 .x22 (d.readReg64 .x2)).advancePC
  let f := (e.writeReg64 .x23 (e.readReg64 .x3)).advancePC
  [(⟨7, by decide⟩, s), (⟨8, by decide⟩, a), (⟨9, by decide⟩, b), (⟨10, by decide⟩, c),
    (⟨11, by decide⟩, d), (⟨12, by decide⟩, e), (⟨13, by decide⟩, f)]

theorem capture {base : Addr} {s : State} (image : Loaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 28#64) (grants : InputReads s) :
    WrapperSteps base (captureRows s) s (captureArguments s) := by
  let a := (s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x0 + 8#64))).advancePC
  let b := (a.writeReg64 .x19 (a.readReg64 .x0 + a.readReg64 .x9)).advancePC
  let c := (b.writeReg64 .x20 (b.mem.read64 (b.readReg64 .x0 + 16#64))).advancePC
  let d := (c.writeReg64 .x21 (c.mem.read64 (c.readReg64 .x1 + 0#64))).advancePC
  let e := (d.writeReg64 .x22 (d.readReg64 .x2)).advancePC
  let f := (e.writeReg64 .x23 (e.readReg64 .x3)).advancePC
  let g := (f.writeReg64 .x9 (f.mem.read64 (f.readReg64 .x22 + 0#64))).advancePC
  have pcA : a.pc = base + 32#64 := by simp [a, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  have pcB : b.pc = base + 36#64 := by simp [b, State.advancePC, State.writeReg64, pcA, BitVec.add_assoc]
  have pcC : c.pc = base + 40#64 := by simp [c, State.advancePC, State.writeReg64, pcB, BitVec.add_assoc]
  have pcD : d.pc = base + 44#64 := by simp [d, State.advancePC, State.writeReg64, pcC, BitVec.add_assoc]
  have pcE : e.pc = base + 48#64 := by simp [e, State.advancePC, State.writeReg64, pcD, BitVec.add_assoc]
  have pcF : f.pc = base + 52#64 := by simp [f, State.advancePC, State.writeReg64, pcE, BitVec.add_assoc]
  have count : b.mem.canRead (b.readReg64 .x0 + 16#64) 8 = true := by
    simpa [b, a, State.advancePC, State.readReg64, State.writeReg64, RegFile.write, RegFile.read] using grants.count
  have length : c.mem.canRead (c.readReg64 .x1 + 0#64) 8 = true := by
    simpa [c, b, a, State.advancePC, State.readReg64, State.writeReg64, RegFile.write, RegFile.read] using grants.length
  have capacity : f.mem.canRead (f.readReg64 .x22 + 0#64) 8 = true := by
    simpa [f, e, d, c, b, a, State.advancePC, State.readReg64, State.writeReg64, RegFile.write, RegFile.read] using grants.capacity
  have first := WrapperSteps.one (s := s) ⟨7, by decide⟩ pc (by decide +kernel) image running
    (loadWord base s 0 9 8 grants.offset)
  have second := WrapperSteps.one (s := a) ⟨8, by decide⟩ pcA (by decide +kernel) image running
    (addRegister base a .x19 .x0 .x9)
  have third := WrapperSteps.one (s := b) ⟨9, by decide⟩ pcB (by decide +kernel) image running
    (loadWord base b 0 20 16 count)
  have fourth := WrapperSteps.one (s := c) ⟨10, by decide⟩ pcC (by decide +kernel) image running
    (loadWord base c 1 21 0 length)
  have fifth := WrapperSteps.one (s := d) ⟨11, by decide⟩ pcD (by decide +kernel) image running
    (moveRegister base d .x22 .x2)
  have sixth := WrapperSteps.one (s := e) ⟨12, by decide⟩ pcE (by decide +kernel) image running
    (moveRegister base e .x23 .x3)
  have seventh := WrapperSteps.one (s := f) ⟨13, by decide⟩ pcF (by decide +kernel) image running
    (loadWord base f 22 9 0 capacity)
  have effect : g = captureArguments s := by
    simp [captureArguments, g, f, e, d, c, b, a, State.advancePC, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    funext index
    by_cases same : index = 9#5 <;> simp [same]
  have path := first.append (second.append (third.append (fourth.append (fifth.append (sixth.append seventh)))))
  change WrapperSteps base _ s g at path
  rw [effect] at path
  exact path

end Snappy.FrameUncompress.ARM64
