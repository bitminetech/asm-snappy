import SnappyProofs.Uncompress.RISCV64Arithmetic
import SnappyProofs.Uncompress.RISCV64Result

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat)
open Snappy.ReadLength.RISCV64 (Event afterBranchView containsOffset)

theorem readStatus {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (pc : cursor.cpu.pc = start.place.code + 44#64) :
    ∃ after : Cursor start,
      Step start.place.code (Snappy.ReadLength.RISCV64.site start.place.code 44 2) cursor.machine after.machine ∧
      after.cpu = { cursor.cpu with
        pc := start.place.code + (if cursor.cpu.reg 10#5 = 0#64 then 46#64 else 118#64) } ∧
      after.memory = cursor.memory := by
  let site := reviewed 44
  have target : cursor.cpu.pc + (((37 : BitVec 8) ++ 0#1).signExtend 13).signExtend 64 =
      start.place.code + 118#64 := by
    rw [pc, BitVec.add_assoc]
    rfl
  have profile := cursorProfile entry cursor
  have ran := retireBNEZAt cursor.machine cursor.cpu cursor.registers _ profile.misaValue
    (by decide +kernel) 37 rfl (evenPC entry target (by decide))
  obtain ⟨after, retired, shape, memory⟩ := advanceRegister entry cursor (site := site) rfl pc ran (fun _ _ => rfl)
  refine ⟨after, ?_, ?_, memory⟩
  · have event : observed cursor.cpu site = Snappy.ReadLength.RISCV64.site start.place.code 44 2 := by
      unfold observed Snappy.ReadLength.RISCV64.site
      rw [pc]
      rfl
    exact event ▸ retired
  · rw [shape, target]
    have next : (cursor.cpu.advance 2).pc = start.place.code + 46#64 := by
      change cursor.cpu.pc + 2#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    rw [next]
    change { cursor.cpu with pc := if cursor.cpu.reg 10#5 = 0#64 then start.place.code + 46#64
        else start.place.code + 118#64 } = _
    by_cases zero : cursor.cpu.reg 10#5 = 0#64
    · rw [ite_eq_left zero, ite_eq_left zero]
    · rw [ite_eq_right zero, ite_eq_right zero]

def guardFrontTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 46 2 [⟨.read, p.stackAt 96, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 48 2 [⟨.read, p.stackAt 104, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 50 4 [⟨.read, p.output, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 54 2]

def guardCPU (p : Placement) (cpu : CPU) (memory : Memory) : CPU :=
  let length := (cpu.put 7 (memory.read64 (p.stackAt 96))).advance 2
  let used := (length.put 28 (memory.read64 (p.stackAt 104))).advance 2
  let capacity := (used.put 5 (memory.read64 p.output)).advance 4
  (capacity.put 6 24).advance 2

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
theorem guardFront {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (pc : cursor.cpu.pc = start.place.code + 46#64) (held : cursor.cpu.reg 9#5 = start.place.output)
    (sp : cursor.cpu.reg 2#5 = start.place.stack.base) :
    ∃ after : Cursor start, Path start.place.code (guardFrontTrace start.place) cursor.machine after.machine ∧
      after.cpu = guardCPU start.place cursor.cpu cursor.memory ∧
      after.memory = cursor.memory := by
  obtain ⟨length, first, lengthCPU, lengthMem⟩ := loadStackAt entry cursor (site := reviewed 46) rfl pc
    ⟨12, by decide⟩ 7 sp ⟨rfl, rfl⟩ (by decide)
  have pc48 : length.cpu.pc = start.place.code + 48#64 := by
    simp [lengthCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]
  have lengthSP : length.cpu.reg 2#5 = start.place.stack.base := by
    simp [lengthCPU, reg_put, sp]
  obtain ⟨used, second, usedCPU, usedMem⟩ := loadStackAt entry length (site := reviewed 48) rfl pc48
    ⟨13, by decide⟩ 28 lengthSP ⟨rfl, rfl⟩ (by decide)
  have pc50 : used.cpu.pc = start.place.code + 50#64 := by
    simp [usedCPU, CPU.advance, pc_put, pc48, BitVec.add_assoc]
  have output : used.cpu.reg 9#5 = start.place.output := by
    simp [usedCPU, lengthCPU, reg_put, held]
  have permission : Readable start.place (used.cpu.reg 9 + (0 : BitVec 12).signExtend 64) 8 := by
    apply Or.inr; apply Or.inr; apply Or.inr
    rw [show used.cpu.reg 9 = start.place.output from output]
    change start.place.outputRegion.contains (start.place.output + 0#64) 8
    rw [BitVec.add_zero]
    exact ⟨Nat.le_refl _, Nat.add_le_add_left (Nat.le_max_right _ _) _⟩
  have alignment : (used.cpu.reg 9 + (0 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show used.cpu.reg 9 = start.place.output from output]
    change (start.place.output + 0#64).toNat % 8 = 0
    rw [BitVec.add_zero]
    exact entry.outputAlign
  obtain ⟨capacity, third, capCPU, capMem⟩ := loadWordAt entry used (site := reviewed 50) rfl pc50 9 5 0
    ⟨rfl, rfl⟩ permission alignment (by decide)
  have pc54 : capacity.cpu.pc = start.place.code + 54#64 := by
    simp [capCPU, CPU.advance, pc_put, pc50, BitVec.add_assoc]
  obtain ⟨after, fourth, finalCPU, finalMem⟩ := advanceRegister entry capacity (site := reviewed 54) rfl pc54
    (retireLI capacity.machine capacity.cpu capacity.registers 6 24) (keepsWrite capacity.cpu 6 _ (by decide))
  have thirdEvent : observed used.cpu (reviewed 50) =
      Snappy.ReadLength.RISCV64.site start.place.code 50 4 [⟨.read, start.place.output, 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc50]
    change _ ++ ([⟨.read, used.cpu.reg 9 + 0#64, 8⟩] : Event) = _
    rw [show used.cpu.reg 9 = start.place.output from output, BitVec.add_zero]
    rfl
  have fourthEvent : observed capacity.cpu (reviewed 54) = Snappy.ReadLength.RISCV64.site start.place.code 54 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc54]
    rfl
  rw [thirdEvent] at third
  rw [fourthEvent] at fourth
  refine ⟨after, .cons first (.cons second (.cons third (.cons fourth (.empty _ _)))), ?_, ?_⟩
  · rw [finalCPU, capCPU, (show used.cpu.reg 9 = start.place.output from output), usedCPU, lengthCPU, usedMem, lengthMem]
    have zero : (0 : BitVec 12).signExtend 64 = 0#64 := by decide +kernel
    rw [zero, BitVec.add_zero]
    rfl
  · exact finalMem.trans (capMem.trans (usedMem.trans lengthMem))

def capacityTrace (p : Placement) (envelope : Bool) : List Event :=
  Snappy.ReadLength.RISCV64.site p.code 56 4 ::
    if envelope then [] else [Snappy.ReadLength.RISCV64.site p.code 60 4, Snappy.ReadLength.RISCV64.site p.code 64 4]

set_option maxHeartbeats 1600000 in
theorem guardCapacity {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (pc : cursor.cpu.pc = start.place.code + 56#64) (envelope : cursor.cpu.reg 6#5 = 24#64) :
    let short := decide ((cursor.cpu.reg 5#5).toNat < 24)
    let capacity := cursor.cpu.reg 5#5 - 24#64
    let small := decide (capacity.toNat < (cursor.cpu.reg 7#5).toNat)
    ∃ after : Cursor start, Path start.place.code (capacityTrace start.place short) cursor.machine after.machine ∧
      after.cpu = { (if short then cursor.cpu else cursor.cpu.put 5 capacity) with
        pc := start.place.code + (if short || small then 116#64 else 68#64) } ∧
      after.memory = cursor.memory := by
  dsimp only
  have aligned56 : Sail.BitVec.access (cursor.cpu.pc + (60 : BitVec 13).signExtend 64) 0 = 0#1 := by
    apply evenPC entry (offset := 116) _ (by decide)
    rw [pc, BitVec.add_assoc]
    rfl
  obtain ⟨checked, first, comparedCPU, comparedMemory⟩ :=
    branchAt entry cursor (site := reviewed 56) rfl pc 5 6 60 .BLTU ⟨rfl, rfl⟩ aligned56
  have firstEvent : observed cursor.cpu (reviewed 56) = Snappy.ReadLength.RISCV64.site start.place.code 56 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  rw [firstEvent] at first
  have decision : branchTaken .BLTU (cursor.cpu.reg 5) (cursor.cpu.reg 6) =
      decide ((cursor.cpu.reg 5#5).toNat < 24) := by
    change decide ((cursor.cpu.reg 5#5).toNat < (cursor.cpu.reg 6#5).toNat) = _
    rw [envelope]
    rfl
  rw [decision] at comparedCPU
  by_cases short : (cursor.cpu.reg 5#5).toNat < 24
  · refine ⟨checked, ?_, ?_, comparedMemory⟩
    · simpa only [capacityTrace, decide_eq_true short, ite_true] using Path.cons first (Path.empty _ _)
    · rw [comparedCPU, afterBranchView, decide_eq_true short]
      change { cursor.cpu with pc := cursor.cpu.pc + (60 : BitVec 13).signExtend 64 } =
         { cursor.cpu with pc := start.place.code + 116#64 }
      rw [pc, BitVec.add_assoc]
      rfl
  · rw [decide_eq_false short] at comparedCPU
    have pc60 : checked.cpu.pc = start.place.code + 60#64 := by
      rw [comparedCPU]
      change cursor.cpu.pc + 4#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    obtain ⟨subtracted, second, subtractedCPU, subtractedMemory⟩ :=
      advanceRegister entry checked (site := reviewed 60) rfl pc60
        (retireSub checked.machine checked.cpu checked.registers 5 5 6) (keepsWrite checked.cpu 5 _ (by decide))
    have pc64 : subtracted.cpu.pc = start.place.code + 64#64 := by
      simp [subtractedCPU, CPU.advance, pc_put, pc60, BitVec.add_assoc]
    have aligned64 : Sail.BitVec.access (subtracted.cpu.pc + (52 : BitVec 13).signExtend 64) 0 = 0#1 := by
      apply evenPC entry (offset := 116) _ (by decide)
      rw [pc64, BitVec.add_assoc]
      rfl
    obtain ⟨after, third, finalCPU, finalMemory⟩ :=
      branchAt entry subtracted (site := reviewed 64) rfl pc64 5 7 52 .BLTU ⟨rfl, rfl⟩ aligned64
    have secondEvent : observed checked.cpu (reviewed 60) = Snappy.ReadLength.RISCV64.site start.place.code 60 4 := by
      unfold observed Snappy.ReadLength.RISCV64.site
      rw [pc60]
      rfl
    have thirdEvent : observed subtracted.cpu (reviewed 64) = Snappy.ReadLength.RISCV64.site start.place.code 64 4 := by
      unfold observed Snappy.ReadLength.RISCV64.site
      rw [pc64]
      rfl
    rw [secondEvent] at second
    rw [thirdEvent] at third
    refine ⟨after, ?_, ?_, finalMemory.trans (subtractedMemory.trans comparedMemory)⟩
    · simpa only [capacityTrace, decide_eq_false short, Bool.false_eq_true, ite_false] using
        Path.cons first (Path.cons second (Path.cons third (Path.empty _ _)))
    · have gps : subtracted.cpu.gprs = (cursor.cpu.put 5 (cursor.cpu.reg 5#5 - 24#64)).gprs := by
        rw [subtractedCPU, comparedCPU]
        change (cursor.cpu.put 5 (cursor.cpu.reg 5#5 - cursor.cpu.reg 6#5)).gprs = _
        rw [envelope]
      have reg5 : subtracted.cpu.reg 5#5 = cursor.cpu.reg 5#5 - 24#64 := by
        change CPU.reg subtracted.cpu 5#5 = _
        rw [subtractedCPU, comparedCPU]
        change (cursor.cpu.put 5 (cursor.cpu.reg 5#5 - cursor.cpu.reg 6#5)).reg 5#5 = _
        simp [reg_put, envelope]
      have reg7 : subtracted.cpu.reg 7#5 = cursor.cpu.reg 7#5 := by
        rw [subtractedCPU, comparedCPU]
        change (cursor.cpu.put 5 (cursor.cpu.reg 5#5 - cursor.cpu.reg 6#5)).reg 7#5 = _
        simp [reg_put]
      rw [finalCPU]
      unfold afterBranchView
      rw [gps, pc64]
      change CPU.mk (if decide ((subtracted.cpu.reg 5#5).toNat < (subtracted.cpu.reg 7#5).toNat)
          then start.place.code + 64#64 + 52#64 else start.place.code + 64#64 + 4#64)
        (cursor.cpu.put 5 (cursor.cpu.reg 5#5 - 24#64)).gprs = _
      rw [reg5, reg7, decide_eq_false short]
      by_cases small : (cursor.cpu.reg 5#5 - 24#64).toNat < (cursor.cpu.reg 7#5).toNat
      · simp only [decide_eq_true small, Bool.false_or, Bool.false_eq_true, ite_true, ite_false, BitVec.add_assoc]
        rfl
      · simp only [decide_eq_false small, Bool.false_or, Bool.false_eq_true, ite_false, BitVec.add_assoc]
        rfl

end Snappy.Uncompress.RISCV64
