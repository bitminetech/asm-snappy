import SnappyProofs.Compress.RISCV64Gate
import SnappyProofs.Compress.RISCV64Frame

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region containsOffset separatedPoint)
open SnappyProofs.ARM64Memory

theorem stackAt_add (p : Placement) (off i : Nat) :
    p.stackAt off + BitVec.ofNat 64 i = p.stackAt (off + i) := by
  simp [Placement.stackAt, BitVec.ofNat_add, BitVec.add_assoc]

theorem frameOutside {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (n : Nat)
    (count : n ≤ 9) (a : Addr) (outside : ¬start.place.fullStack.contains a 1) :
    (frameMemory start n).cells a = start.memory.cells a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [frameMemory_next]
    have original := ih (by omega)
    rw [← original]
    apply write64_cells_outside
    intro i small same
    rw [same, stackAt_add] at outside
    exact outside (stackWithin entry (by omega : 8 * n + i + 1 ≤ 112) (by decide))

theorem scratchStackSeparate {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    start.place.scratch.disjoint start.place.fullStack := by
  have pairs := entry.separate
  change [start.place.wrapperPC, start.place.sizePC, start.place.rawPC raw,
    start.place.input, start.place.output, start.place.scratch, start.place.fullStack].Pairwise
    Region.disjoint at pairs
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at pairs
  exact pairs.2.2.2.2.2.1 start.place.fullStack rfl

theorem loadScratchValue {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    (frameMemory start 9).read64 start.place.scratch.base = BitVec.ofNat 64 start.place.scratchCapacity := by
  have original : start.memory.read64 start.place.scratch.base =
      BitVec.ofNat 64 start.place.scratchCapacity := by
    rw [← entry.scratchHeader, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← original]
  apply read64_eq_of_cells
  intro i small
  apply frameOutside entry 9 (by decide)
  have within := containsOffset (entry.valid start.place.scratch (by simp))
    (by have minimum := entry.scratchGeometric.1; omega : i + 1 ≤ start.place.scratch.size) (by decide)
  intro stack
  exact separatedPoint (scratchStackSeparate entry) within stack

def scratchLoadCPU (start : Invocation) : CPU :=
  ((countGateCPU start).put 5 (BitVec.ofNat 64 start.place.scratchCapacity)).advance 4
def scratchUpperCPU (start : Invocation) : CPU :=
  ((scratchLoadCPU start).put 6 32768).advance 2
def scratchThresholdCPU (start : Invocation) : CPU :=
  ((scratchUpperCPU start).put 6 32776).advance 2
def scratchGateCPU (start : Invocation) : CPU :=
  {scratchThresholdCPU start with pc := start.place.code + (if start.place.scratchCapacity < 32776 then 190 else 58)}

def scratchTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 46 4 [⟨.read, p.scratch.base, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 50 2,
   Snappy.ReadLength.RISCV64.site p.code 52 2,
   Snappy.ReadLength.RISCV64.site p.code 54 4]

theorem scratchGate {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (placed : cur.cpu = countGateCPU start) (memory : cur.memory = frameMemory start 9)
    (accepted : acceptedCount start) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code (scratchTrace start.place)
      cur.machine after.machine ∧ after.cpu = scratchGateCPU start ∧ after.memory = cur.memory := by
  have pc46 : cur.cpu.pc = start.place.code + 46#64 := by
    simp [placed, countGateCPU, accepted]
  have arg : cur.cpu.reg 19 = start.place.scratch.base := by
    have h : (gateCPU start).reg 19#5 = start.place.scratch.base := (exposedRegisters entry).2.2.2.1
    exact (congrArg (fun v : CPU => v.reg 19) placed).trans h
  have address : cur.cpu.reg 19 + (0 : BitVec 12).signExtend 64 = start.place.scratch.base := by
    change cur.cpu.reg 19#5 + 0#64 = _
    rw [BitVec.add_zero]
    exact arg
  have read : Readable start.place (cur.cpu.reg 19 + (0 : BitVec 12).signExtend 64) 8 := by
    rw [address]
    exact .inl (.inr (.inr (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)))
  have align : (cur.cpu.reg 19 + (0 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [address]
    exact entry.alignment.2.2.2.2
  let at46 := reviewed 46
  obtain ⟨loaded, step46, loadedCPU, loadedMem⟩ := loadWordAt entry cur (site := at46)
    rfl pc46 19 5 0 ⟨rfl, rfl⟩ read align
  have loadView : loaded.cpu = scratchLoadCPU start := by
    rw [loadedCPU, address, memory, loadScratchValue entry, placed]
    rfl
  have loadEvent : observed cur.cpu at46 = Snappy.ReadLength.RISCV64.site start.place.code 46 4
      [⟨.read, start.place.scratch.base, 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc46]
    change _ ++ ([⟨.read, cur.cpu.reg 19 + (0 : BitVec 12).signExtend 64, 8⟩] : Event) = _
    rw [address]
    rfl
  have pc50 : loaded.cpu.pc = start.place.code + 50#64 := by
    simp [loadView, scratchLoadCPU, countGateCPU, accepted, CPU.advance, CPU.put, BitVec.add_assoc]
  obtain ⟨upper, step50, upperCPU, upperMem⟩ := registerAt entry loaded (site := reviewed 50)
    rfl rfl pc50 rfl rfl rfl (retireUpper loaded.machine loaded.cpu loaded.registers 6 8)
  have upperView : upper.cpu = scratchUpperCPU start := by rw [upperCPU, loadView]; rfl
  have pc52 : upper.cpu.pc = start.place.code + 52#64 := by
    simp [upperView, scratchUpperCPU, scratchLoadCPU, countGateCPU, accepted, CPU.advance, CPU.put, BitVec.add_assoc]
  obtain ⟨threshold, step52, thresholdCPU, thresholdMem⟩ := registerAt entry upper (site := reviewed 52)
    rfl rfl pc52 rfl rfl rfl (retireCompressedAddImmediate upper.machine upper.cpu upper.registers 6 8)
  have thresholdView : threshold.cpu = scratchThresholdCPU start := by
    rw [thresholdCPU, upperView]
    rfl
  have pc54 : threshold.cpu.pc = start.place.code + 54#64 := by
    simp [thresholdView, scratchThresholdCPU, scratchUpperCPU, scratchLoadCPU, countGateCPU, accepted,
      CPU.advance, CPU.put, BitVec.add_assoc]
  have takenTarget : threshold.cpu.pc + (136 : BitVec 13).signExtend 64 = start.place.code + 190#64 := by
    rw [pc54, BitVec.add_assoc]
    rfl
  let at54 := reviewed 54
  obtain ⟨after, step54, afterCPU, afterMem⟩ := branchAt entry threshold (site := at54) rfl
    pc54 5 6 136 .BLTU ⟨rfl, rfl⟩ (evenPC entry takenTarget (by decide))
  have gateEvent : observed threshold.cpu at54 = Snappy.ReadLength.RISCV64.site start.place.code 54 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc54]
    rfl
  refine ⟨after, .next (loadEvent ▸ step46) (.next step50 (.next step52 (.next (gateEvent ▸ step54)
    (.done _)))), ?_, afterMem.trans (thresholdMem.trans (upperMem.trans loadedMem))⟩
  have numSize : start.place.scratchCapacity < 2 ^ 64 := by
    rw [← entry.scratchHeader]
    exact (start.memory.read64 start.place.scratch.base).isLt
  have predicate : branchTaken .BLTU (threshold.cpu.reg 5) (threshold.cpu.reg 6) =
      decide (start.place.scratchCapacity < 32776) := by
    unfold branchTaken
    have cap : threshold.cpu.reg 5#5 = BitVec.ofNat 64 start.place.scratchCapacity := by
      rw [thresholdView]
      rfl
    have required : threshold.cpu.reg 6#5 = 32776 := by rw [thresholdView]; rfl
    change decide ((threshold.cpu.reg 5#5).toNat < (threshold.cpu.reg 6#5).toNat) = _
    rw [cap, required, BitVec.toNat_ofNat, Nat.mod_eq_of_lt numSize]
    rfl
  have next : (threshold.cpu.advance 4).pc = start.place.code + 58#64 := by
    change threshold.cpu.pc + 4#64 = _
    rw [pc54, BitVec.add_assoc]
    rfl
  rw [afterCPU, predicate, takenTarget, next, thresholdView]
  unfold scratchGateCPU
  by_cases small : start.place.scratchCapacity < 32776 <;> simp [small]

end Snappy.Compress.RISCV64
