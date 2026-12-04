import SnappyProofs.Compress.RISCV64PlacementRegs

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.GetUncompressedLength.RISCV64 (retireMove retireAdd)

def chunkSize (p : Placement) (processed : Nat) : Nat := min (p.bytes.length - processed) 65536

theorem chunkSelect {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc128 : cur.cpu.pc = start.place.code + 128#64) (regs : SuccessRegisters start.place cur.cpu)
    (processed : Nat) (position : cur.cpu.reg 21 = BitVec.ofNat 64 processed)
    (bounds : processed ≤ start.place.bytes.length) :
    ∃ after : Cursor start, Encoder.Retirement wrapperImage start.place.code
      (Snappy.ReadLength.RISCV64.site start.place.code 128 4) cur.machine after.machine ∧
      after.cpu.pc = start.place.code + (if processed = start.place.bytes.length then 168 else 132) ∧
      (∀ r : Reg, after.cpu.reg r = cur.cpu.reg r) ∧ after.memory = cur.memory := by
  have target : cur.cpu.pc + (40 : BitVec 13).signExtend 64 = start.place.code + 168#64 := by
    rw [pc128, BitVec.add_assoc]
    rfl
  let at128 := reviewed 128
  obtain ⟨after, retired, cpu, mem⟩ := branchAt entry cur (site := at128) rfl pc128 21 18 40 .BGEU
    ⟨rfl, rfl⟩ (evenPC entry target (by decide))
  have noData : observed cur.cpu at128 = Snappy.ReadLength.RISCV64.site start.place.code 128 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc128]
    rfl
  have lengthBound := entry.inputGeometric.2.2.2.2
  have done : branchTaken .BGEU (cur.cpu.reg 21) (cur.cpu.reg 18) = decide (processed = start.place.bytes.length) := by
    change decide ((cur.cpu.reg 18).toNat ≤ (cur.cpu.reg 21).toNat) = _
    rw [regs.count, position, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lengthBound, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bounds lengthBound)]
    by_cases eq : processed = start.place.bytes.length
    · simp [eq]
    · have beyond : ¬start.place.bytes.length ≤ processed := by omega
      simp [eq, beyond]
  have following : (cur.cpu.advance 4).pc = start.place.code + 132#64 := by
    change cur.cpu.pc + 4#64 = _
    rw [pc128, BitVec.add_assoc]
    rfl
  refine ⟨after, noData ▸ retired, ?_, ?_, mem⟩
  · rw [cpu]
    change (if branchTaken .BGEU (cur.cpu.reg 21) (cur.cpu.reg 18) then cur.cpu.pc + (40 : BitVec 13).signExtend 64
      else (cur.cpu.advance 4).pc) = _
    rw [done, target, following]
    by_cases eq : processed = start.place.bytes.length <;> simp [eq]
  · intro r
    rw [cpu]
    rfl

def chooseChunkTrace (p : Placement) (processed : Nat) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 132 4,
   Snappy.ReadLength.RISCV64.site p.code 136 2,
   Snappy.ReadLength.RISCV64.site p.code 138 4] ++
    (if p.bytes.length - processed < 65536 then [] else [Snappy.ReadLength.RISCV64.site p.code 142 2])

theorem chooseChunk {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc132 : cur.cpu.pc = start.place.code + 132#64) (regs : SuccessRegisters start.place cur.cpu)
    (processed : Nat) (position : cur.cpu.reg 21 = BitVec.ofNat 64 processed)
    (bounds : processed ≤ start.place.bytes.length) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code (chooseChunkTrace start.place processed)
      cur.machine after.machine ∧ after.cpu.pc = start.place.code + 144#64 ∧
      after.cpu.reg 5 = BitVec.ofNat 64 (chunkSize start.place processed) ∧
      (∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → after.cpu.reg r = cur.cpu.reg r) ∧ after.memory = cur.memory := by
  obtain ⟨remaining, step132, remainingCPU, remainingMem⟩ := registerAt entry cur (site := reviewed 132)
    rfl rfl pc132 rfl rfl rfl (Snappy.Uncompress.RISCV64.retireSub cur.machine cur.cpu cur.registers 5 18 21)
  have count : remaining.cpu.reg 5 = BitVec.ofNat 64 (start.place.bytes.length - processed) := by
    have lengthBound := entry.inputGeometric.2.2.2.2
    rw [remainingCPU]
    change cur.cpu.reg 18 - cur.cpu.reg 21 = _
    rw [regs.count, position]
    apply BitVec.eq_of_toNat_eq
    have width : ∀ n ≤ start.place.bytes.length, (BitVec.ofNat 64 n).toNat = n := by
      intro n small
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small lengthBound)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, width _ bounds, width _ (Nat.le_refl _)]; exact bounds),
      width _ (Nat.le_refl _), width _ bounds, width _ (Nat.sub_le ..)]
  have pc136 : remaining.cpu.pc = start.place.code + 136#64 := by
    simp [remainingCPU, CPU.advance, CPU.put, pc132, BitVec.add_assoc]
  obtain ⟨limit, step136, limitCPU, limitMem⟩ := registerAt entry remaining (site := reviewed 136)
    rfl rfl pc136 rfl rfl rfl (retireUpper remaining.machine remaining.cpu remaining.registers 6 16)
  have capacity : limit.cpu.reg 6 = 65536 := by rw [limitCPU]; rfl
  have count' : limit.cpu.reg 5 = BitVec.ofNat 64 (start.place.bytes.length - processed) := by
    have eq : limit.cpu.reg 5#5 = remaining.cpu.reg 5#5 := by
      simp [limitCPU, CPU.advance, CPU.put, CPU.reg]
    exact eq.trans count
  have pc138 : limit.cpu.pc = start.place.code + 138#64 := by
    simp [limitCPU, CPU.advance, CPU.put, pc136, BitVec.add_assoc]
  have target : limit.cpu.pc + (6 : BitVec 13).signExtend 64 = start.place.code + 144#64 := by
    rw [pc138, BitVec.add_assoc]
    rfl
  let at138 := reviewed 138
  obtain ⟨checked, step138, checkedCPU, checkedMem⟩ := branchAt entry limit (site := at138) rfl pc138
    5 6 6 .BLTU ⟨rfl, rfl⟩ (evenPC entry target (by decide))
  have event : observed limit.cpu at138 = Snappy.ReadLength.RISCV64.site start.place.code 138 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc138]
    rfl
  have predicate : branchTaken .BLTU (limit.cpu.reg 5) (limit.cpu.reg 6) =
      decide (start.place.bytes.length - processed < 65536) := by
    change decide ((limit.cpu.reg 5).toNat < (limit.cpu.reg 6).toNat) = _
    have n := entry.inputGeometric.2.2.2.2
    rw [count', capacity, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start.place.bytes.length - processed < 2 ^ 64)]
    rfl
  have fallthrough : (limit.cpu.advance 4).pc = start.place.code + 142#64 := by
    change limit.cpu.pc + 4#64 = _
    rw [pc138, BitVec.add_assoc]
    rfl
  have publicPC : checked.cpu.pc =
      if start.place.bytes.length - processed < 65536 then start.place.code + 144#64 else start.place.code + 142#64 := by
    rw [checkedCPU]
    change (if branchTaken .BLTU (limit.cpu.reg 5) (limit.cpu.reg 6) then
      limit.cpu.pc + (6 : BitVec 13).signExtend 64 else (limit.cpu.advance 4).pc) = _
    rw [predicate, target, fallthrough]
    by_cases short : start.place.bytes.length - processed < 65536 <;> simp [short]
  have kept (r : Reg) (five : r ≠ 5#5) (six : r ≠ 6#5) : checked.cpu.reg r = cur.cpu.reg r := by
    simp [checkedCPU, limitCPU, remainingCPU, CPU.advance, CPU.put, CPU.reg, five, six]
  have mem : checked.memory = cur.memory := checkedMem.trans (limitMem.trans remainingMem)
  by_cases short : start.place.bytes.length - processed < 65536
  · have eq : checked.cpu.reg 5 = limit.cpu.reg 5 := by rw [checkedCPU]; rfl
    simp only [chooseChunkTrace, short, ite_true, List.append_nil]
    exact ⟨checked, .next step132 (.next step136 (.next (event ▸ step138) (.done _))),
      by simpa [short] using publicPC, by rw [eq, count', chunkSize, Nat.min_eq_left (by omega)], kept, mem⟩
  · have pc142 : checked.cpu.pc = start.place.code + 142#64 := by simpa [short] using publicPC
    obtain ⟨after, step142, afterCPU, afterMem⟩ := registerAt entry checked (site := reviewed 142)
      rfl rfl pc142 rfl rfl rfl (retireMove checked.machine checked.cpu checked.registers 5 6)
    simp only [chooseChunkTrace, short, ite_false]
    refine ⟨after, .next step132 (.next step136 (.next (event ▸ step138) (.next step142 (.done _)))),
      ?_, ?_, ?_, afterMem.trans mem⟩
    · simp [afterCPU, CPU.advance, CPU.put, pc142, BitVec.add_assoc]
    · rw [afterCPU, chunkSize, Nat.min_eq_right (by omega)]
      have eq : checked.cpu.reg 6#5 = limit.cpu.reg 6#5 := by rw [checkedCPU]; rfl
      have cap : checked.cpu.gprs 6#5 = 65536 := by simpa [CPU.reg] using eq.trans capacity
      simp [CPU.advance, CPU.put, CPU.reg, cap]
    · intro r five six
      have noChange : after.cpu.reg r = checked.cpu.reg r := by simp [afterCPU, CPU.advance, CPU.put, CPU.reg, five]
      exact noChange.trans (kept r five six)

end Snappy.Compress.RISCV64
