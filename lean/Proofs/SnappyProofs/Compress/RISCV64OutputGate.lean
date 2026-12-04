import SnappyProofs.Compress.RISCV64Capacity
import SnappyProofs.Compress.RISCV64Restore

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region containsOffset separatedPoint)
open SnappyProofs.ARM64Memory

def sizedFrame (start : Invocation) : Memory :=
  (frameMemory start 9).write64 (start.place.stackAt 80) (BitVec.ofNat 64 (requiredCapacity start.place))

theorem outputStackSeparate {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    start.place.output.disjoint start.place.fullStack := by
  have pairs := entry.separate
  change [start.place.wrapperPC, start.place.sizePC, start.place.rawPC raw,
    start.place.input, start.place.output, start.place.scratch, start.place.fullStack].Pairwise Region.disjoint at pairs
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at pairs
  exact pairs.2.2.2.2.1 start.place.fullStack (.inr rfl)

theorem outputCapacityWord {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    (sizedFrame start).read64 start.place.output.base = BitVec.ofNat 64 start.place.outputCapacity := by
  have word : start.memory.read64 start.place.output.base = BitVec.ofNat 64 start.place.outputCapacity := by
    rw [← entry.outputHeader, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← word]
  apply read64_eq_of_cells
  intro i limit
  let address := start.place.output.base + BitVec.ofNat 64 i
  have within : start.place.output.contains address 1 :=
    containsOffset (entry.valid start.place.output (by simp))
      (by have minimum := entry.outputGeometric.1; omega : i + 1 ≤ start.place.output.size) (by decide)
  have outside : ¬start.place.fullStack.contains address 1 :=
    fun wrapped => separatedPoint (outputStackSeparate entry) within wrapped
  change (sizedFrame start).cells address = start.memory.cells address
  rw [← frameOutside entry 9 (by decide) address outside]
  unfold sizedFrame
  apply write64_cells_outside
  intro j small intersects
  apply outside
  rw [intersects, stackAt_add]
  exact stackWithin entry (by omega : 80 + j + 1 ≤ 112) (by decide)

def outputGateTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 64 2 [⟨.read, p.stackAt 80, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 66 4 [⟨.read, p.output.base, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 70 4]

theorem outputGate {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc64 : cur.cpu.pc = start.place.code + 64#64) (regs : SuccessRegisters start.place cur.cpu)
    (memory : cur.memory = sizedFrame start) (accepted : acceptedCount start) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code (outputGateTrace start.place) cur.machine after.machine ∧
      after.cpu.pc = start.place.code + (if start.place.outputCapacity < requiredCapacity start.place then 190 else 74) ∧
      SuccessRegisters start.place after.cpu ∧ Untouched cur.cpu after.cpu ∧ after.memory = cur.memory := by
  let first := reviewed 64
  obtain ⟨required, firstStep, requiredCPU, requiredRAM⟩ :=
    loadStackAt entry cur (site := first) rfl pc64 10 5 regs.stack ⟨rfl, rfl⟩
  have pc66 : required.cpu.pc = start.place.code + 66#64 := by
    simp [requiredCPU, CPU.advance, CPU.put, pc64, BitVec.add_assoc]
  have address : required.cpu.reg 20 + (0 : BitVec 12).signExtend 64 = start.place.output.base := by
    have keep : cur.cpu.reg 20#5 = start.place.output.base := regs.output
    change required.cpu.reg 20#5 + 0#64 = _
    simp [requiredCPU, CPU.advance, CPU.put, CPU.reg, BitVec.add_zero, show cur.cpu.gprs 20#5 = _ by
      simpa [CPU.reg] using keep]
  have read : Readable start.place (required.cpu.reg 20 + (0 : BitVec 12).signExtend 64) 8 := by
    rw [address]
    exact .inl (.inr (.inr (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)))
  have align : (required.cpu.reg 20 + (0 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [address]
    exact entry.alignment.2.2.2.1
  let second := reviewed 66
  obtain ⟨available, secondStep, availableCPU, availableRAM⟩ := loadWordAt entry required (site := second)
    rfl pc66 20 6 0 ⟨rfl, rfl⟩ read align
  have secondEvent : observed required.cpu second = Snappy.ReadLength.RISCV64.site start.place.code 66 4
      [⟨.read, start.place.output.base, 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc66]
    change _ ++ ([⟨.read, required.cpu.reg 20 + (0 : BitVec 12).signExtend 64, 8⟩] : Event) = _
    rw [address]
    rfl
  have pc70 : available.cpu.pc = start.place.code + 70#64 := by
    simp [availableCPU, CPU.advance, CPU.put, pc66, BitVec.add_assoc]
  have jump : available.cpu.pc + (120 : BitVec 13).signExtend 64 = start.place.code + 190#64 := by
    rw [pc70, BitVec.add_assoc]
    rfl
  let third := reviewed 70
  obtain ⟨after, thirdStep, afterCPU, afterMem⟩ := branchAt entry available (site := third) rfl
    pc70 6 5 120 .BLTU ⟨rfl, rfl⟩ (evenPC entry jump (by decide))
  have thirdEvent : observed available.cpu third = Snappy.ReadLength.RISCV64.site start.place.code 70 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc70]
    rfl
  have requiredWord : required.cpu.reg 5#5 = BitVec.ofNat 64 (requiredCapacity start.place) := by
    rw [requiredCPU, memory]
    have exactWord : (sizedFrame start).read64 (start.place.stackAt 80) =
        BitVec.ofNat 64 (requiredCapacity start.place) := write64_read64_same _ _ _
    change ((cur.cpu.put 5 ((sizedFrame start).read64 (start.place.stackAt 80))).advance 2).reg 5#5 = _
    rw [exactWord]
    rfl
  have availableWord : available.cpu.reg 6#5 = BitVec.ofNat 64 start.place.outputCapacity := by
    rw [availableCPU, address, requiredRAM, memory, outputCapacityWord entry]
    rfl
  have calcSize : requiredCapacity start.place < 2 ^ 64 := by
    unfold requiredCapacity
    have n : start.place.bytes.length < 2 ^ 32 := accepted
    omega
  have outputSize : start.place.outputCapacity < 2 ^ 64 := by
    rw [← entry.outputHeader]
    exact (start.memory.read64 start.place.output.base).isLt
  have test : branchTaken .BLTU (available.cpu.reg 6) (available.cpu.reg 5) =
      decide (start.place.outputCapacity < requiredCapacity start.place) := by
    have compare : available.cpu.reg 5#5 = required.cpu.reg 5#5 := by
      simp [availableCPU, CPU.advance, CPU.put, CPU.reg]
    change decide ((available.cpu.reg 6#5).toNat < (available.cpu.reg 5#5).toNat) = _
    rw [availableWord, compare, requiredWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outputSize,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt calcSize]
  have fallthrough : (available.cpu.advance 4).pc = start.place.code + 74#64 := by
    change available.cpu.pc + 4#64 = _
    rw [pc70, BitVec.add_assoc]
    rfl
  have preserved (r : Reg) (five : r ≠ 5#5) (six : r ≠ 6#5) :
      after.cpu.reg r = cur.cpu.reg r := by
    rw [afterCPU, availableCPU, requiredCPU]
    simp [CPU.advance, CPU.put, CPU.reg, five, six]
  refine ⟨after, .next firstStep (.next (secondEvent ▸ secondStep) (.next (thirdEvent ▸ thirdStep) (.done _))),
    ?_, ?_, ?_, afterMem.trans (availableRAM.trans requiredRAM)⟩
  · rw [afterCPU]
    change (if branchTaken .BLTU (available.cpu.reg 6) (available.cpu.reg 5) then
      available.cpu.pc + (120 : BitVec 13).signExtend 64 else (available.cpu.advance 4).pc) = _
    rw [test, jump, fallthrough]
    by_cases h : start.place.outputCapacity < requiredCapacity start.place <;> simp [h]
  · exact ⟨(preserved 2 (by decide) (by decide)).trans regs.stack,
      (preserved 9 (by decide) (by decide)).trans regs.payload,
      (preserved 18 (by decide) (by decide)).trans regs.count,
      (preserved 19 (by decide) (by decide)).trans regs.scratch,
      (preserved 20 (by decide) (by decide)).trans regs.output⟩
  · intro r stable
    exact preserved r (stableApart stable (by decide : (5#5 : Reg) ∈ changedRegisters))
      (stableApart stable (by decide : (6#5 : Reg) ∈ changedRegisters))

end Snappy.Compress.RISCV64
