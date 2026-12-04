import SnappyProofs.FrameCompress.RISCV64FixedRegs
import SnappyProofs.FrameCompress.RISCV64Limit

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event)

def outputGateTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 66 4 [⟨.read, p.output.base, 8⟩],
    Snappy.ReadLength.RISCV64.site p.code 70 2, Snappy.ReadLength.RISCV64.site p.code 72 4] ++
      if p.outputCapacity < 24 then []
      else [Snappy.ReadLength.RISCV64.site p.code 76 4, Snappy.ReadLength.RISCV64.site p.code 80 4]

private theorem capHead : Linear 70 [.cLi 7 24] :=
  .step (reviewed 70) rfl rfl rfl rfl (.stop _)

private theorem capSubtract : Linear 76 [.sub 6 6 7] :=
  .step (reviewed 76) rfl rfl rfl rfl (.stop _)

theorem output_gate {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (atGate : cur.cpu.pc = start.place.code + 66#64) (state : GateRegisters start.place cur.cpu)
    (capacityWord : (cur.memory.read64 start.place.output.base).toNat = start.place.outputCapacity)
    (limitWord : cur.cpu.reg 5 = linkedCapacity (BitVec.ofNat 64 start.place.bytes.length)) :
    ∃ finish : Cursor start, Path start.place.code (outputGateTrace start.place) cur.machine finish.machine ∧
      finish.cpu.pc = start.place.code +
        (if start.place.outputCapacity < requiredCapacity start.place then 438#64 else 84#64) ∧
      GateRegisters start.place finish.cpu ∧ FixedRegs cur.cpu finish.cpu ∧ finish.memory = cur.memory := by
  have owned : Readable start.place start.place.output.base 8 := by
    exact .inl (.inr (.inr (.inr (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))))
  obtain ⟨cap, read, capView, capMem⟩ := load_cap_row entry cur (offset := 66)
    20 6 rfl rfl atGate ⟨rfl, rfl⟩ state.output owned entry.alignment.2.2.2.1
  have pc70 : cap.cpu.pc = start.place.code + 70#64 := by
    rw [capView]
    change cur.cpu.pc + 4#64 = _
    rw [atGate, BitVec.add_assoc]
    rfl
  obtain ⟨fixed, loadFixed, fixedView, fixedMem⟩ := capHead.replay entry cap pc70
  have pc72 : fixed.cpu.pc = start.place.code + 72#64 := by
    rw [fixedView]
    change cap.cpu.pc + 2#64 = _
    rw [pc70, BitVec.add_assoc]
    rfl
  obtain ⟨tested, testedStep, testedView, testedMem⟩ := branch_row entry fixed (offset := 72) (target := 438)
    6 7 366 .BLTU rfl rfl pc72 ⟨rfl,rfl⟩ (by decide +kernel) (by decide)
  have limit : (cur.cpu.reg 5).toNat = SnappyReference.frameBound start.place.bytes.length := by
    rw [limitWord]
    exact linkedCapacity_exact entry.source_length
  have capVal : (fixed.cpu.reg 6).toNat = start.place.outputCapacity := by
    have word : fixed.cpu.reg 6 = cur.memory.read64 start.place.output.base := by
      rw [fixedView, capView]
      rfl
    rw [word, capacityWord]
  have check : branchTaken .BLTU (fixed.cpu.reg 6) (fixed.cpu.reg 7) =
      decide (start.place.outputCapacity < 24) := by
    have word : fixed.cpu.reg 7 = 24#64 := by rw [fixedView]; rfl
    change decide ((fixed.cpu.reg 6).toNat < (fixed.cpu.reg 7).toNat) = _
    rw [capVal, word]
    rfl
  have preserved (r : Reg) (d6 : r ≠ 6#5) (d7 : r ≠ 7#5) : tested.cpu.reg r = cur.cpu.reg r := by
    rw [testedView]
    change fixed.cpu.reg r = cur.cpu.reg r
    rw [fixedView, capView]
    simp [sequence, Operation.apply, Operation.width, Operation.destination, CPU.advance, CPU.reg, CPU.put, d6, d7]
  have geometry : GateRegisters start.place tested.cpu :=
    ⟨(preserved 2 (by decide) (by decide)).trans state.stack,
      (preserved 9 (by decide) (by decide)).trans state.payload,
      (preserved 18 (by decide) (by decide)).trans state.count,
      (preserved 19 (by decide) (by decide)).trans state.scratch,
      (preserved 20 (by decide) (by decide)).trans state.output⟩
  have before : tested.memory = cur.memory := testedMem.trans (fixedMem.trans capMem)
  have first := Path.step read (loadFixed.append (.step testedStep (.done _)))
  by_cases tooSmall : start.place.outputCapacity < 24
  · have refuse : start.place.outputCapacity < requiredCapacity start.place := by
      unfold requiredCapacity
      omega
    refine ⟨tested, ?_, ?_, geometry, fun r fixed => preserved r (fixed.ne (by decide)) (fixed.ne (by decide)), before⟩
    · simpa [outputGateTrace, tooSmall, linearTrace, Operation.width] using first
    · rw [testedView, check]
      simp [tooSmall, refuse]
  · have pc76 : tested.cpu.pc = start.place.code + 76#64 := by
      rw [testedView, check]
      simp [tooSmall]
    obtain ⟨remaining, subtracts, subView, subMem⟩ := capSubtract.replay entry tested pc76
    have pc80 : remaining.cpu.pc = start.place.code + 80#64 := by
      rw [subView]
      change tested.cpu.pc + 4#64 = _
      rw [pc76, BitVec.add_assoc]
      rfl
    obtain ⟨finish, finishStep, finishView, finishMem⟩ := branch_row entry remaining (offset := 80) (target := 438)
      6 5 358 .BLTU rfl rfl pc80 ⟨rfl,rfl⟩ (by decide +kernel) (by decide)
    have minus : (remaining.cpu.reg 6).toNat = start.place.outputCapacity - 24 := by
      have word : tested.cpu.reg 7 = 24#64 := by
        rw [testedView, fixedView]
        rfl
      have room : (tested.cpu.reg 6).toNat = start.place.outputCapacity := by
        rw [testedView]
        exact capVal
      have changed : remaining.cpu.reg 6 = tested.cpu.reg 6 - tested.cpu.reg 7 := by
        rw [subView]
        rfl
      rw [changed, word, BitVec.toNat_sub_of_le]
      · exact congrArg (fun n : Nat => n - 24) room
      · change 24 ≤ (tested.cpu.reg 6).toNat
        omega
    have keeps (r : Reg) (diff : r ≠ 6#5) : finish.cpu.reg r = tested.cpu.reg r := by
      rw [finishView]
      change remaining.cpu.reg r = tested.cpu.reg r
      rw [subView]
      simp [sequence, Operation.apply, Operation.width, Operation.destination, CPU.reg, CPU.put, CPU.advance, diff]
    have exactLimit : (remaining.cpu.reg 5).toNat = SnappyReference.frameBound start.place.bytes.length := by
      have same : remaining.cpu.reg 5 = finish.cpu.reg 5 := by rw [finishView]; rfl
      rw [same, keeps 5 (by decide), preserved 5 (by decide) (by decide)]
      exact limit
    have condition : branchTaken .BLTU (remaining.cpu.reg 6) (remaining.cpu.reg 5) =
        decide (start.place.outputCapacity < requiredCapacity start.place) := by
      change decide ((remaining.cpu.reg 6).toNat < (remaining.cpu.reg 5).toNat) = _
      rw [minus, exactLimit]
      unfold requiredCapacity
      by_cases small : start.place.outputCapacity < 24 + SnappyReference.frameBound start.place.bytes.length
      · have prior : start.place.outputCapacity - 24 < SnappyReference.frameBound start.place.bytes.length := by omega
        simp [small, prior]
      · have prior : ¬ start.place.outputCapacity - 24 < SnappyReference.frameBound start.place.bytes.length := by omega
        simp [small, prior]
    refine ⟨finish, ?_, ?_, ⟨(keeps 2 (by decide)).trans geometry.stack, (keeps 9 (by decide)).trans geometry.payload,
      (keeps 18 (by decide)).trans geometry.count, (keeps 19 (by decide)).trans geometry.scratch,
      (keeps 20 (by decide)).trans geometry.output⟩, ?_, finishMem.trans (subMem.trans before)⟩
    · simpa [outputGateTrace, tooSmall, linearTrace, Operation.width] using
        first.append (subtracts.append (.step finishStep (.done _)))
    · rw [finishView, condition]
      by_cases insufficient : start.place.outputCapacity < requiredCapacity start.place <;> simp [insufficient]
    · exact fun r fixed => (keeps r (fixed.ne (by decide))).trans
        (preserved r (fixed.ne (by decide)) (fixed.ne (by decide)))

end Snappy.FrameCompress.RISCV64
