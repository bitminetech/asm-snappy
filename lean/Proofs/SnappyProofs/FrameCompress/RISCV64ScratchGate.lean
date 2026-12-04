import SnappyProofs.FrameCompress.RISCV64GateControl
import SnappyProofs.FrameCompress.RISCV64FixedRegs

noncomputable section

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event Region)

def scratchOps : List Operation := [.cUpper 6 27, .addImm 6 6 (-1320)]

theorem scratchOps_linked : Linear 40 scratchOps := by
  exact .step (reviewed 40) rfl rfl rfl rfl (.step (reviewed 42) rfl rfl rfl rfl (.stop _))

def scratchGateTrace (p : Placement) : List Event :=
  Snappy.ReadLength.RISCV64.site p.code 36 4 [⟨.read, p.scratch.base, 8⟩] ::
    linearTrace p.code 40 scratchOps ++ [Snappy.ReadLength.RISCV64.site p.code 46 4]

theorem scratch_gate {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (atGate : cur.cpu.pc = start.place.code + 36#64) (state : GateRegisters start.place cur.cpu)
    (room : (cur.memory.read64 start.place.scratch.base).toNat = start.place.scratchCapacity) :
    ∃ finish : Cursor start, Path start.place.code (scratchGateTrace start.place) cur.machine finish.machine ∧
      finish.cpu.pc = start.place.code +
        (if start.place.scratchCapacity < 109272 then 438#64 else 50#64) ∧
      GateRegisters start.place finish.cpu ∧ FixedRegs cur.cpu finish.cpu ∧ finish.memory = cur.memory := by
  have owns : Readable start.place start.place.scratch.base 8 := by
    apply Or.inl
    exact .inr (.inr (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))
  obtain ⟨loaded, read, view, mem⟩ :=
    load_cap_row entry cur (offset := 36) 19 5 rfl rfl atGate ⟨rfl, rfl⟩ state.scratch owns entry.alignment.2.2.2.2
  have placed : loaded.cpu.pc = start.place.code + 40#64 := by
    simp only [view, CPU.advance, CPU.put, atGate, BitVec.add_assoc]
    rfl
  obtain ⟨threshold, eval, prepared, stable⟩ := scratchOps_linked.replay entry loaded placed
  have pc : threshold.cpu.pc = start.place.code + 46#64 := by
    simp only [prepared, scratchOps, sequence, List.foldl_cons, List.foldl_nil, Operation.apply, Operation.width,
      CPU.advance, CPU.put, placed, BitVec.add_assoc]
    rfl
  obtain ⟨finish, tested, branch, returned⟩ := branch_row entry threshold (offset := 46) (target := 438)
    5 6 392 .BLTU rfl rfl pc ⟨rfl, rfl⟩ (by decide +kernel) (by decide)
  have check : (threshold.cpu.reg 5).toNat = start.place.scratchCapacity := by
    have first : threshold.cpu.reg 5 = cur.memory.read64 start.place.scratch.base := by
      rw [prepared, view]
      rfl
    rw [first, room]
  have scratchLimit : threshold.cpu.reg 6 = 109272#64 := by
    rw [prepared]
    change ((27#6).signExtend 20 ++ 0#12).signExtend 64 + ((-1320 : BitVec 12).signExtend 64) = _
    decide +kernel
  have decision : branchTaken .BLTU (threshold.cpu.reg 5) (threshold.cpu.reg 6) =
      decide (start.place.scratchCapacity < 109272) := by
    change decide ((threshold.cpu.reg 5).toNat < (threshold.cpu.reg 6).toNat) = _
    rw [check, scratchLimit]
    rfl
  have reg (r : Reg) (avoid5 : r ≠ 5) (avoid6 : r ≠ 6) :
      finish.cpu.reg r = cur.cpu.reg r := by
    rw [branch]
    change threshold.cpu.reg r = cur.cpu.reg r
    rw [prepared, view]
    have avoid5' : r ≠ 5#5 := avoid5
    have avoid6' : r ≠ 6#5 := avoid6
    simp [scratchOps, sequence, Operation.apply, Operation.width, Operation.destination, CPU.reg, CPU.put,
      CPU.advance, avoid5', avoid6']
  refine ⟨finish, .step read (eval.append (.step tested (.done _))), ?_,
    ⟨(reg 2 (by decide) (by decide)).trans state.stack, (reg 9 (by decide) (by decide)).trans state.payload,
      (reg 18 (by decide) (by decide)).trans state.count, (reg 19 (by decide) (by decide)).trans state.scratch,
      (reg 20 (by decide) (by decide)).trans state.output⟩, fun r fixed => reg r (fixed.ne (by decide)) (fixed.ne (by decide)), returned.trans (stable.trans mem)⟩
  rw [branch, decision]
  by_cases small : start.place.scratchCapacity < 109272 <;> simp [small]

end Snappy.FrameCompress.RISCV64
