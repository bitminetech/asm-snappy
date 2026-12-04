import SnappyProofs.FrameCompress.RISCV64FixedRegs
import SnappyProofs.FrameCompress.RISCV64ScratchGate
import SnappyProofs.FrameCompress.RISCV64Bounds

noncomputable section

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event)

def limitOps : List Operation :=
  [.cUpper 5 16, .cAddImm 5 (-1), .cAdd 5 18, .srli 5 5 16, .cSlli 5 3,
    .cAdd 5 18, .cAddImm 5 10]

theorem limitOps_linked : Linear 50 limitOps := by
  exact .step (reviewed 50) rfl rfl rfl rfl
    (.step (reviewed 52) rfl rfl rfl rfl
      (.step (reviewed 54) rfl rfl rfl rfl
        (.step (reviewed 56) rfl rfl rfl rfl
          (.step (reviewed 60) rfl rfl rfl rfl
            (.step (reviewed 62) rfl rfl rfl rfl
              (.step (reviewed 64) rfl rfl rfl rfl (.stop _)))))))

theorem frameLimit {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (cur : Cursor start) (pc : cur.cpu.pc = start.place.code + 50#64) (state : GateRegisters start.place cur.cpu) :
    ∃ after : Cursor start, Path start.place.code (linearTrace start.place.code 50 limitOps) cur.machine after.machine ∧
      after.cpu.pc = start.place.code + 66#64 ∧ after.cpu.reg 5 = linkedCapacity (BitVec.ofNat 64 start.place.bytes.length) ∧
      GateRegisters start.place after.cpu ∧ FixedRegs cur.cpu after.cpu ∧ after.memory = cur.memory := by
  obtain ⟨finish, executed, view, mem⟩ := limitOps_linked.replay entry cur pc
  have regs (r : Reg) (diff : r ≠ 5) : finish.cpu.reg r = cur.cpu.reg r := by
    rw [view]
    have diff' : r ≠ 5#5 := diff
    simp [sequence, limitOps, Operation.apply, Operation.width, Operation.destination, CPU.reg, CPU.put, CPU.advance, diff']
  refine ⟨finish, executed, ?_, ?_, ⟨(regs 2 (by decide)).trans state.stack, (regs 9 (by decide)).trans state.payload,
    (regs 18 (by decide)).trans state.count, (regs 19 (by decide)).trans state.scratch,
    (regs 20 (by decide)).trans state.output⟩, fun r fixed => regs r (fixed.ne (by decide)), mem⟩
  · simp only [view, sequence, limitOps, List.foldl_cons, List.foldl_nil, Operation.apply, Operation.width,
      CPU.advance, CPU.put, pc, BitVec.add_assoc]
    rfl
  · have count : cur.cpu.gprs 18 = BitVec.ofNat 64 start.place.bytes.length := by
      simpa [CPU.reg] using state.count
    rw [view]
    simp (config := {decide := true}) only [sequence, limitOps, List.foldl_cons, List.foldl_nil, Operation.apply,
      Operation.value, Operation.width, Operation.destination, CPU.reg, CPU.put, CPU.advance, ite_true, ite_false]
    have rounded : (((16 : BitVec 6).signExtend 20).append 0#12).signExtend 64 +
        (((-1 : BitVec 6).signExtend 12).signExtend 64) = 65535#64 := by decide +kernel
    have ten : ((10 : BitVec 6).signExtend 12).signExtend 64 = 10#64 := by decide +kernel
    rw [rounded, ten, count]
    rfl

end Snappy.FrameCompress.RISCV64
