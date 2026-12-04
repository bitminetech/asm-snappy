import SnappyProofs.FrameUncompress.RISCV64Prologue
import SnappyProofs.FrameUncompress.RISCV64LocalRows

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region Event site containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (retireMove byteOffsetNat)

def argumentEvents (p : Placement) : List Event :=
  [site p.code 20 4 [⟨.read, p.input + 8#64, 8⟩],
    site p.code 24 4,
    site p.code 28 4 [⟨.read, p.input + 16#64, 8⟩],
    site p.code 32 4 [⟨.read, p.wanted, 8⟩],
    site p.code 36 2, site p.code 38 2,
    site p.code 40 4 [⟨.read, p.output, 8⟩]]

structure Arguments (start : Invocation) (cpu : CPU) : Prop where
  counter : cpu.pc = start.place.code + 44#64
  stack : cpu.reg 2 = start.place.stack
  data : cpu.reg 9 = start.place.data
  count : (cpu.reg 18).toNat = start.place.bytes.size
  target : (cpu.reg 19).toNat = start.place.length
  output : cpu.reg 20 = start.place.output
  consumed : cpu.reg 21 = start.place.consumed
  capacity : (cpu.reg 5).toNat = start.place.capacity

private theorem borrowedSlot {start : Invocation} (entry : Entry start) {region : Region}
    (borrowed : region ∈ start.place.borrowed) {offset : Nat} (bound : offset + 8 ≤ region.size) :
    region.contains (region.base + BitVec.ofNat 64 offset) 8 :=
  containsOffset (entry.mapped region (List.mem_append_left _ (List.mem_append_right _ borrowed))) bound (by decide)

private theorem alignedSlot {start : Invocation} (entry : Entry start) {region : Region}
    (borrowed : region ∈ start.place.borrowed) {offset : Nat} (fits : offset < region.size)
    (base : region.base.toNat % 8 = 0) (lane : offset % 8 = 0) :
    (region.base + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  rw [byteOffsetNat (entry.mapped region (List.mem_append_left _ (List.mem_append_right _ borrowed))) fits]
  omega

set_option maxRecDepth 30000 in
private theorem rows :
    AtRow 20 4 (.LOAD (8, .Regidx 10, .Regidx 5, false, 8)) ∧
    AtRow 24 4 (.RTYPE (.Regidx 5, .Regidx 10, .Regidx 9, .ADD)) ∧
    AtRow 28 4 (.LOAD (16, .Regidx 10, .Regidx 18, false, 8)) ∧
    AtRow 32 4 (.LOAD (0, .Regidx 11, .Regidx 19, false, 8)) ∧
    AtRow 36 2 (.C_MV (.Regidx 20, .Regidx 12)) ∧
    AtRow 38 2 (.C_MV (.Regidx 21, .Regidx 13)) ∧
    AtRow 40 4 (.LOAD (0, .Regidx 20, .Regidx 5, false, 8)) := by
  repeat' apply And.intro
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

private theorem retireAddArgument {start : Invocation} (cursor : Cursor start) :
    RegisterRetires cursor.machine 4 (.RTYPE (.Regidx 5, .Regidx 10, .Regidx 9, .ADD))
      ((cursor.cpu.put 9 (cursor.cpu.reg 10 + cursor.cpu.reg 5)).advance 4) := by
  apply retire_register_write _ _ cursor.registers
  exact run_RTYPE _ cursor.cpu (cursor.registers.next (cursor.cpu.advance 4).pc) 9 10 5 .ADD

private theorem advanceReg (cpu : CPU) (n : Nat) (r : Reg) : (cpu.advance n).reg r = cpu.reg r := rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem replayArgumentRows {start : Invocation} (entry : Entry start) (before : Cursor start)
    (pc : before.cpu.pc = start.place.code + 20#64)
    (stack : before.cpu.reg 2 = start.place.stack)
    (input : before.cpu.reg 10 = start.place.input) (wanted : before.cpu.reg 11 = start.place.wanted)
    (output : before.cpu.reg 12 = start.place.output) (consumed : before.cpu.reg 13 = start.place.consumed)
    (openingCapacity : before.memory.read64 start.place.output = start.memory.read64 start.place.output) :
    ∃ final : Cursor start, Path start.place.code (argumentEvents start.place) before.machine final.machine ∧
      Arguments start final.cpu ∧ final.memory = before.memory ∧
      ∀ r : Reg, r ≠ 5 → r ≠ 9 → r ≠ 18 → r ≠ 19 → r ≠ 20 → r ≠ 21 → final.cpu.reg r = before.cpu.reg r := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := rows
  have header : start.place.header ∈ start.place.borrowed := by simp [Placement.borrowed]
  have expected : start.place.wantedWord ∈ start.place.borrowed := by simp [Placement.borrowed]
  have destination : start.place.outputBytes ∈ start.place.mutable := by simp [Placement.mutable]
  have header8 := borrowedSlot entry header (offset := 8) (by change 8 + 8 ≤ 24; decide)
  have header16 := borrowedSlot entry header (offset := 16) (by change 16 + 8 ≤ 24; decide)
  have wanted0 : start.place.wantedWord.contains start.place.wanted 8 := by
    have bound := borrowedSlot entry expected (offset := 0) (by change 0 + 8 ≤ 8; decide)
    simpa only [BitVec.add_zero, Placement.wantedWord, Placement.outputBytes] using bound
  have output0 : start.place.outputBytes.contains start.place.output 8 := by
    have bound := containsOffset (entryMutable entry destination) (offset := 0) (width := 8)
      (Nat.le_max_left _ _) (by decide)
    simpa only [BitVec.add_zero, Placement.wantedWord, Placement.outputBytes] using bound
  have align8 := alignedSlot entry header (offset := 8) (by change 8 < 24; decide) entry.inputAlign (by decide)
  have align16 := alignedSlot entry header (offset := 16) (by change 16 < 24; decide) entry.inputAlign (by decide)
  have src0 : before.cpu.reg 10 + (8#12).signExtend 64 = start.place.input + 8#64 := by rw [input]; rfl
  obtain ⟨a, p0, aCpu, aMem⟩ := wordRow entry before 10 5 8 c0 pc _ src0
    ⟨_, List.mem_append_left _ header, header8⟩ align8
  have atA : a.cpu.pc = start.place.code + 24#64 := by
    exact advancedPC (offset := 20) (width := 4) pc (congrArg CPU.pc aCpu)
  obtain ⟨b, p1, bCpu, bMem⟩ := registerRow entry a c1 atA (retireAddArgument a) rfl
  have atB : b.cpu.pc = start.place.code + 28#64 := by
    exact advancedPC (offset := 24) (width := 4) atA (congrArg CPU.pc bCpu)
  have src2 : b.cpu.reg 10 + (16#12).signExtend 64 = start.place.input + 16#64 := by
    rw [bCpu, aCpu]
    simp only [advanceReg, reg_put, BitVec.reduceEq, ↓reduceIte]
    change before.cpu.reg 10 + 16#64 = _
    rw [input]
  obtain ⟨c, p2, cCpu, cMem⟩ := wordRow entry b 10 18 16 c2 atB _ src2
    ⟨_, List.mem_append_left _ header, header16⟩ align16
  have atC : c.cpu.pc = start.place.code + 32#64 := by
    exact advancedPC (offset := 28) (width := 4) atB (congrArg CPU.pc cCpu)
  have src3 : c.cpu.reg 11 + (0#12).signExtend 64 = start.place.wanted := by
    rw [cCpu, bCpu, aCpu]
    simp only [advanceReg, reg_put, BitVec.reduceEq, ↓reduceIte]
    change before.cpu.reg 11 + 0#64 = _
    rwa [BitVec.add_zero]
  obtain ⟨d, p3, dCpu, dMem⟩ := wordRow entry c 11 19 0 c3 atC _ src3
    ⟨_, List.mem_append_left _ expected, wanted0⟩ entry.wantedAlign
  have atD : d.cpu.pc = start.place.code + 36#64 := by
    exact advancedPC (offset := 32) (width := 4) atC (congrArg CPU.pc dCpu)
  obtain ⟨e, p4, eCpu, eMem⟩ := registerRow entry d c4 atD (retireMove d.machine d.cpu d.registers 20 12) rfl
  have atE : e.cpu.pc = start.place.code + 38#64 := by
    exact advancedPC (offset := 36) (width := 2) atD (congrArg CPU.pc eCpu)
  obtain ⟨f, p5, fCpu, fMem⟩ := registerRow entry e c5 atE (retireMove e.machine e.cpu e.registers 21 13) rfl
  have atF : f.cpu.pc = start.place.code + 40#64 := by
    exact advancedPC (offset := 38) (width := 2) atE (congrArg CPU.pc fCpu)
  have storedOutput : f.cpu.reg 20 = start.place.output := by
    rw [fCpu, eCpu, dCpu, cCpu, bCpu, aCpu]
    simpa [advanceReg, reg_put] using output
  have src6 : f.cpu.reg 20 + (0#12).signExtend 64 = start.place.output := by
    change f.cpu.reg 20 + 0#64 = _
    rwa [BitVec.add_zero]
  obtain ⟨g, p6, gCpu, gMem⟩ := wordRow entry f 20 5 0 c6 atF _ src6
    ⟨_, List.mem_append_right _ destination, output0⟩ entry.outputAlign
  have atG : g.cpu.pc = start.place.code + 44#64 := by
    exact advancedPC (offset := 40) (width := 4) atF (congrArg CPU.pc gCpu)
  have original := gMem.trans (fMem.trans (eMem.trans (dMem.trans (cMem.trans (bMem.trans aMem)))))
  have offset : before.memory.read64 (start.place.input + 8#64) =
      start.memory.read64 (start.place.input + 8#64) := borrowedReadWord entry before header header8
  have inputSize : b.memory.read64 (start.place.input + 16#64) = start.memory.read64 (start.place.input + 16#64) :=
    borrowedReadWord entry b header header16
  have outputSize := borrowedReadWord entry c expected wanted0
  refine ⟨g, .step p0 (.step p1 (.step p2 (.step p3 (.step p4 (.step p5 (.step p6 (.done _))))))),
    ⟨atG, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, original, ?_⟩
  · rw [gCpu, fCpu, eCpu, dCpu, cCpu, bCpu, aCpu]
    simpa [advanceReg, reg_put] using stack
  · rw [gCpu, fCpu, eCpu, dCpu, cCpu, bCpu, aCpu]
    simp only [advanceReg, reg_put, BitVec.reduceEq, ↓reduceIte]
    change before.cpu.reg 10 + before.memory.read64 (start.place.input + 8#64) = _
    rw [input, offset]
    exact entry.offsetWord
  · rw [gCpu, fCpu, eCpu, dCpu, cCpu]
    simp only [advanceReg, reg_put, BitVec.reduceEq, ↓reduceIte]
    rw [inputSize]
    exact entry.countWord
  · rw [gCpu, fCpu, eCpu, dCpu]
    simpa [advanceReg, reg_put, outputSize] using entry.wantedWord
  · rw [gCpu]
    simpa [advanceReg, reg_put] using storedOutput
  · rw [gCpu, fCpu, eCpu, dCpu, cCpu, bCpu, aCpu]
    simpa [advanceReg, reg_put] using consumed
  · rw [gCpu]
    simp only [advanceReg, reg_put, BitVec.reduceEq, ↓reduceIte]
    rw [fMem, eMem, dMem, cMem, bMem, aMem, openingCapacity]
    exact entry.capacityWord

  · intro r h5 h9 h18 h19 h20 h21
    by_cases zero : r = 0
    · rw [zero, reg_zero, reg_zero]
    · rw [gCpu, fCpu, eCpu, dCpu, cCpu, bCpu, aCpu]
      simp only [advanceReg, reg_put, ite_eq_right zero, ite_eq_right h5, ite_eq_right h9,
        ite_eq_right h18, ite_eq_right h19, ite_eq_right h20, ite_eq_right h21]

end Snappy.FrameUncompress.RISCV64
