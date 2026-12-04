import SnappyProofs.FrameCompress.ARM64Entry
import SnappyProofs.FrameCompressSize.ARM64

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.FrameCompressSize.ARM64 (model_add_result)

def assign (s : State) (r : Reg) (value : Addr) : State :=
  (s.writeReg64 r value).advancePC

theorem assignPC (s : State) (r : Reg) (value : Addr) :
    (assign s r value).pc = s.pc + 4#64 := rfl

theorem assignMemory (s : State) (r : Reg) (value : Addr) :
    (assign s r value).mem = s.mem := by
  cases r <;> rfl

theorem assignRunning (s : State) (r : Reg) (value : Addr) :
    (assign s r value).status = s.status := by
  cases r <;> rfl

theorem assignOther (s : State) {read destination : BitVec 5} (value : Addr) (different : read ≠ destination) :
    (assign s (.gpr destination) value).readReg64 (.gpr read) = s.readReg64 (.gpr read) := by
  by_cases zero : destination = 31#5
  · simp [assign, State.writeReg64, State.advancePC, State.readReg64, RegFile.read, zero]
  · simp [assign, State.writeReg64, State.advancePC, State.readReg64, RegFile.read, RegFile.write, zero, different]

set_option maxHeartbeats 2000000 in
theorem evalRead64 (base : Addr) (s : State) (destination : Reg) (source : BitVec 5) (displacement : Addr)
    (readable : s.mem.canRead (s.readReg64 (.gpr source) + displacement) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false destination (.Offset (.gpr source) displacement)) s =
      assign s destination (s.mem.read64 (s.readReg64 (.gpr source) + displacement)) := by
  simp only [State.readReg64, beq_iff_eq] at readable
  simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, State.readReg64, State.writeReg,
    Memory.readSized, MemWidth.bytes, assign, readable]

theorem evalAdd (base : Addr) (s : State) (destination first second : Reg) :
    (program base).evalInst (.addSubShift .W64 .ADD destination first second .LSL 0) s =
      assign s destination (s.readReg64 first + s.readReg64 second) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, model_add_result, assign]

theorem evalMove (base : Addr) (s : State) (destination source : Reg) :
    (program base).evalInst (.logicalShift .W64 .ORR destination .xzr source .LSL 0) s =
      assign s destination (s.readReg64 source) := by
  simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.readReg, State.writeReg, State.readReg64, assign]

theorem evalAddImmediate (base : Addr) (s : State) (dst source : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD dst source imm false) s =
      assign s dst (s.readReg64 source + imm.zeroExtend 64) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg, State.readReg64, model_add_result, assign]

end Snappy.FrameCompress.ARM64
