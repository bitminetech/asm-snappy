import SnappyProofs.FrameCompressSize.RISCV64Setup

noncomputable section

namespace Snappy.FrameCompressSize.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar
open Snappy.CompressSize.RISCV64 (DecodeProfile DecodeProfile.after FetchedRun FetchedRun.append)

private def shortSite := instructionSites[4]'(by decide)
private def finalBranchSite := instructionSites[9]'(by decide)

def imageFirstBranch : List Snappy.CompressSize.RISCV64.Site := [shortSite]
def imageSecondBranch : List Snappy.CompressSize.RISCV64.Site := [finalBranchSite]
def imageOverhead : List Snappy.CompressSize.RISCV64.Site := (instructionSites.drop 5).take 4

def firstTarget (cpu : CPU) (base count : Addr) : CPU :=
  { cpu with pc := base + if carry count 65535#64 then 36#64 else 12#64 }

/-- The first carry branches directly to `TOO_LARGE`; otherwise control
reaches the overhead calculation. -/
theorem run_first_branch {entry machine : RegisterMachine} {memory : Memory} {base count : Addr}
    {s : CPU} (start : Stage entry machine memory s) (pc : s.pc = base + 8#64)
    (result : s.reg 5 = firstRound count) (arg : s.reg 12 = count)
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry) :
    ∃ final, FetchedRun base machine imageFirstBranch final ∧
      Stage entry final memory (firstTarget s base count) ∧ final.mem = machine.mem := by
  let localProfile := profile.after start.same
  have target : s.pc + (28 : BitVec 13).signExtend 64 = base + 36#64 := by simp [pc, BitVec.add_assoc]
  have next : (s.advance 4).pc = base + 12#64 := by simp [CPU.advance, pc, BitVec.add_assoc]
  have aligned : Sail.BitVec.access (s.pc + (28 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [target]
    exact code.aligned (instructionSites[13]'(by decide)) (List.getElem_mem (by decide))
  have branch := retire_BTYPE machine s start.view 5 12 28 .BLTU _ localProfile.misaValue
    (by decide +kernel) aligned
  have condition : branchTaken .BLTU (s.reg 5) (s.reg 12) = carry count 65535#64 := by
    rw [result, arg]
    exact first_branch count
  dsimp only at branch
  rw [condition, target, next] at branch
  have step : RegisterRetires machine 4 (.BTYPE (28, .Regidx 12, .Regidx 5, .BLTU))
      (firstTarget s base count) := by
    unfold firstTarget
    split <;> simp_all
  exact register_step code profile bare start (site := shortSite) (List.getElem_mem (by decide)) pc step

private def dividedCPU (s : CPU) : CPU := (s.put 5 (s.reg 5 >>> 16)).advance 4
private def multipliedCPU (s : CPU) : CPU :=
  let divided := dividedCPU s
  (divided.put 5 (divided.reg 5 <<< 3)).advance 2
private def headedCPU (s : CPU) : CPU :=
  let multiplied := multipliedCPU s
  (multiplied.put 5 (multiplied.reg 5 + 34#64)).advance 4

def sizedCPU (s : CPU) : CPU :=
  let headed := headedCPU s
  (headed.put 5 (headed.reg 5 + headed.reg 12)).advance 2

theorem sized_regs (s : CPU) (count : Addr) (rounded : s.reg 5 = firstRound count)
    (length : s.reg 12 = count) :
    (sizedCPU s).reg 5 = overhead count + count ∧ (sizedCPU s).reg 12 = count := by
  simp [sizedCPU, headedCPU, multipliedCPU, dividedCPU, CPU.advance, CPU.put, CPU.reg] at rounded length ⊢
  simp [rounded, length, overhead]

theorem sized_pc (s : CPU) : (sizedCPU s).pc = s.pc + 12#64 := by
  simp [sizedCPU, headedCPU, multipliedCPU, dividedCPU, CPU.advance, CPU.put, BitVec.add_assoc]

theorem sized_keeps (s : CPU) {r : Reg} (other : r ≠ 5#5) : (sizedCPU s).reg r = s.reg r := by
  simp [sizedCPU, headedCPU, multipliedCPU, dividedCPU, CPU.advance, CPU.put, CPU.reg, other]

set_option maxHeartbeats 5000000 in
/-- Execute the quotient, per-chunk overhead, fixed headers and final sum. -/
theorem run_fetched_overhead {entry machine : RegisterMachine} {memory : Memory} {base : Addr}
    {s : CPU} (start : Stage entry machine memory s) (pc : s.pc = base + 12#64)
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry) :
    ∃ final, FetchedRun base machine imageOverhead final ∧
      Stage entry final memory (sizedCPU s) ∧ final.mem = machine.mem := by
  let divide := instructionSites[5]'(by decide)
  let multiply := instructionSites[6]'(by decide)
  let addHeaders := instructionSites[7]'(by decide)
  let addCount := instructionSites[8]'(by decide)
  obtain ⟨m1, path1, stage1, mem1⟩ := register_step code profile bare start
    (site := divide) (List.getElem_mem (by decide)) pc (retire_round_chunks machine s start.view)
  obtain ⟨m2, path2, stage2, mem2⟩ := register_step code profile bare stage1
    (site := multiply) (List.getElem_mem (by decide))
    (by simp [multiply, instructionSites, CPU.put, CPU.advance, pc, BitVec.add_assoc])
    (retire_multiply_overhead m1 (dividedCPU s) stage1.view)
  obtain ⟨m3, path3, stage3, mem3⟩ := register_step code profile bare stage2
    (site := addHeaders) (List.getElem_mem (by decide))
    (by simp [addHeaders, instructionSites, dividedCPU, CPU.put, CPU.advance, pc, BitVec.add_assoc])
    (retire_add_headers m2 (multipliedCPU s) stage2.view)
  obtain ⟨m4, path4, stage4, mem4⟩ := register_step code profile bare stage3
    (site := addCount) (List.getElem_mem (by decide))
    (by simp [addCount, instructionSites, multipliedCPU, dividedCPU, CPU.put, CPU.advance, pc,
      BitVec.add_assoc])
    (retire_add_count m3 (headedCPU s) stage3.view)
  exact ⟨m4, path1.append (path2.append (path3.append path4)), stage4, mem4.trans (mem3.trans (mem2.trans mem1))⟩

def secondTarget (s : CPU) (base count : Addr) : CPU :=
  { s with pc := base + if carry count (overhead count) then 36#64 else 28#64 }

/-- The final overflow check skips the output store on overflow. -/
theorem run_second_branch {entry machine : RegisterMachine} {memory : Memory} {base count : Addr}
    {s : CPU} (start : Stage entry machine memory s) (pc : s.pc = base + 24#64)
    (size : s.reg 5 = overhead count + count) (arg : s.reg 12 = count)
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry) :
    ∃ final, FetchedRun base machine imageSecondBranch final ∧
      Stage entry final memory (secondTarget s base count) ∧ final.mem = machine.mem := by
  let localProfile := profile.after start.same
  have target : s.pc + (12 : BitVec 13).signExtend 64 = base + 36#64 := by simp [pc, BitVec.add_assoc]
  have next : (s.advance 4).pc = base + 28#64 := by simp [CPU.advance, pc, BitVec.add_assoc]
  have aligned : Sail.BitVec.access (s.pc + (12 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [target]
    exact code.aligned (instructionSites[13]'(by decide)) (List.getElem_mem (by decide))
  have branch := retire_BTYPE machine s start.view 5 12 12 .BLTU _ localProfile.misaValue
    (by decide +kernel) aligned
  have condition : branchTaken .BLTU (s.reg 5) (s.reg 12) = carry count (overhead count) := by
    rw [size, arg]
    exact second_branch count
  dsimp only at branch
  rw [condition, target, next] at branch
  have step : RegisterRetires machine 4 (.BTYPE (12, .Regidx 12, .Regidx 5, .BLTU))
      (secondTarget s base count) := by
    unfold secondTarget
    split <;> simp_all
  exact register_step code profile bare start (site := finalBranchSite) (List.getElem_mem (by decide)) pc step

end Snappy.FrameCompressSize.RISCV64
