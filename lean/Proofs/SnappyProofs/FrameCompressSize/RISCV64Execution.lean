import SnappyProofs.FrameCompressSize.RISCV64Finish
import SnappyProofs.RISCV64Path

noncomputable section

namespace Snappy.FrameCompressSize.RISCV64

set_option maxRecDepth 32768

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar
open Snappy.CompressSize.RISCV64 (Site Site.offset Site.instruction DecodeProfile CountLoadGrant countWord
  FetchedRun FetchedRun.append)

/-- The one public choice of framed-size path, including both overflow exits. -/
def executedSites (count : Addr) : List Site := imageSetup ++ imageFirstBranch ++
  if carry count 65535#64 then imageRefusal else imageOverhead ++ imageSecondBranch ++
    if carry count (overhead count) then imageRefusal else imageStore ++ imageSuccess

def firstCPU (s : CPU) (base count : Addr) : CPU := firstTarget (roundedCPU s count) base count

def secondCPU (s : CPU) (base count : Addr) : CPU := secondTarget (sizedCPU (firstCPU s base count)) base count

def refused (count : Addr) : Bool := carry count 65535#64 || carry count (overhead count)

def endCPU (s : CPU) (base count : Addr) : CPU :=
  if carry count 65535#64 then returnCPU (firstCPU s base count) false
  else if carry count (overhead count) then returnCPU (secondCPU s base count) false
  else returnCPU ((secondCPU s base count).advance 4) true

def endMemory (m : Memory) (output count : Addr) : Memory :=
  if refused count then m else m.write64 output (total count)

def endPhysicalRAM (m : RegisterMachine) (output count : Addr) :=
  if refused count then m.mem else (writeSize m output (total count)).mem

theorem first_keeps (s : CPU) (base count : Addr) {r : Reg} (other : r ≠ 5#5) (notCount : r ≠ 12#5) :
    (firstCPU s base count).reg r = s.reg r := by
  simpa only [firstCPU, firstTarget, CPU.reg] using rounded_keeps s count other notCount

theorem second_keeps (s : CPU) (base count : Addr) {r : Reg} (other : r ≠ 5#5) (notCount : r ≠ 12#5) :
    (secondCPU s base count).reg r = s.reg r := by
  have same := (sized_keeps (firstCPU s base count) other).trans (first_keeps s base count other notCount)
  simpa only [secondCPU, secondTarget, CPU.reg] using same

theorem end_keeps (s : CPU) (base count : Addr) {r : Reg} (other : r ≠ 5#5) (notCount : r ≠ 12#5)
    (notStatus : r ≠ 10#5) : (endCPU s base count).reg r = s.reg r := by
  have first := first_keeps s base count other notCount
  have second := second_keeps s base count other notCount
  unfold endCPU
  split
  · simpa [returnCPU, CPU.advance, CPU.put, CPU.reg, notStatus] using first
  · split <;> simpa [returnCPU, CPU.advance, CPU.put, CPU.reg, notStatus] using second

private theorem pathPrefix {base : Addr} {m1 m2 m3 final : RegisterMachine} {rest : List Site}
    (one : FetchedRun base m1 imageSetup m2) (two : FetchedRun base m2 imageFirstBranch m3)
    (after : FetchedRun base m3 rest final) :
    FetchedRun base m1 (imageSetup ++ imageFirstBranch ++ rest) final :=
  (one.append two).append after

private theorem storeRAM_congr (bytes : List (Nat × BitVec 8)) (a b : RegisterMachine)
    (same : a.mem = b.mem) : (putByteList a bytes).mem = (putByteList b bytes).mem := by
  induction bytes generalizing a b with
  | nil => exact same
  | cons byte rest ih =>
    change (putByteList { a with mem := a.mem.insert byte.1 byte.2 } rest).mem =
      (putByteList { b with mem := b.mem.insert byte.1 byte.2 } rest).mem
    apply ih
    rw [same]

set_option maxHeartbeats 7000000 in
/-- Execute the whole loaded frame-sizing function, including the success
store and the two overflow refusals. -/
theorem replay_invocation (m : RegisterMachine) (s : CPU) (memory : Memory) (base : Addr)
    (start : Stage m m memory s) (pc : s.pc = base) (load : CountLoadGrant m s memory)
    (code : CallCode m memory base) (profile : DecodeProfile m) (bare : BareMachine m)
    (separate : CodeOutputDisjoint base (s.reg 11))
    (store : ∀ machine cpu, SystemRegistersAgree m machine → cpu.reg 11 = s.reg 11 → OutputGrant machine cpu) :
    let count := countWord memory s
    ∃ final, FetchedRun base m (executedSites count) final ∧
      Stage m final (endMemory memory (s.reg 11) count) (endCPU s base count) ∧
      final.mem = endPhysicalRAM m (s.reg 11) count := by
  let count := countWord memory s
  let rounded := roundedCPU s count
  let first := firstCPU s base count
  let sized := sizedCPU first
  let second := secondCPU s base count
  change ∃ final, FetchedRun base m (executedSites count) final ∧
    Stage m final (endMemory memory (s.reg 11) count) (endCPU s base count) ∧
    final.mem = endPhysicalRAM m (s.reg 11) count
  obtain ⟨m1, path1, stage1, mem1⟩ := run_fetched_setup m s memory base start pc load code profile bare
  obtain ⟨roundedSize, roundedCount⟩ := rounded_regs s count
  have roundedPC : rounded.pc = base + 8#64 := (rounded_pc s count).trans (congrArg (· + 8#64) pc)
  obtain ⟨m2, path2, stage2, mem2⟩ := run_first_branch stage1 roundedPC roundedSize roundedCount code profile bare
  have m2Mem : m2.mem = m.mem := mem2.trans mem1
  by_cases early : carry count 65535#64 = true
  · have tailPC : first.pc = base + 36#64 := by simp [first, firstCPU, firstTarget, early]
    obtain ⟨final, exits, status, bytes⟩ := run_fetched_tail (s := first) false stage2 tailPC code profile bare
    refine ⟨final, ?_, ?_, ?_⟩
    · simpa only [executedSites, early, ite_true, Bool.false_eq_true, ite_false] using pathPrefix path1 path2 exits
    · simpa only [endMemory, endCPU, refused, early, ite_true, Bool.true_or, first, firstCPU, count] using status
    · simpa only [endPhysicalRAM, refused, early, ite_true, Bool.true_or] using bytes.trans m2Mem
  · have overheadPC : first.pc = base + 12#64 := by simp [first, firstCPU, firstTarget, early]
    obtain ⟨m3, path3, stage3, mem3⟩ := run_fetched_overhead (s := first) stage2 overheadPC code profile bare
    have fstSize : first.reg 5 = firstRound count := by
      simpa only [first, firstCPU, firstTarget, CPU.reg] using roundedSize
    have fstCount : first.reg 12 = count := by
      simpa only [first, firstCPU, firstTarget, CPU.reg] using roundedCount
    obtain ⟨computed, length⟩ := sized_regs first count fstSize fstCount
    have checkPC : sized.pc = base + 24#64 := by
      simp [sized, sized_pc, overheadPC, BitVec.add_assoc]
    obtain ⟨m4, path4, stage4, mem4⟩ := run_second_branch (s := sized) stage3 checkPC computed length code profile bare
    have m4Mem : m4.mem = m.mem := mem4.trans (mem3.trans m2Mem)
    by_cases late : carry count (overhead count) = true
    · have tailPC : second.pc = base + 36#64 := by simp [second, secondCPU, secondTarget, late]
      obtain ⟨final, exits, status, bytes⟩ := run_fetched_tail (s := second) false stage4 tailPC code profile bare
      refine ⟨final, ?_, ?_, ?_⟩
      · simpa only [executedSites, early, late, ite_eq_right, ite_true, Bool.false_eq_true, ite_false] using
          pathPrefix path1 path2 ((path3.append path4).append exits)
      · simpa [endMemory, endCPU, refused, early, late] using status
      · simpa [endPhysicalRAM, refused, early, late] using bytes.trans m4Mem
    · have storePC : second.pc = base + 28#64 := by simp [second, secondCPU, secondTarget, late]
      have addr : second.reg 11 = s.reg 11 := second_keeps s base count (by decide) (by decide)
      have value : second.reg 5 = total count := by
        have sum : sized.reg 5 = total count := computed.trans (BitVec.add_comm _ _)
        simpa only [second, secondCPU, secondTarget, CPU.reg] using sum
      obtain ⟨m5, writes, stage5, mem5⟩ := run_fetched_store (s := second) stage4 storePC
        (store m4 second stage4.same addr) code profile bare
      rw [addr, value] at stage5 mem5
      have tailPC : (second.advance 4).pc = base + 32#64 := by
        simp [CPU.advance, storePC, BitVec.add_assoc]
      obtain ⟨final, exits, status, bytes⟩ := run_fetched_tail true stage5 tailPC
        (code.after_store separate (total count)) profile bare
      refine ⟨final, ?_, ?_, ?_⟩
      · simpa only [executedSites, early, late, ite_eq_right, ite_true, Bool.false_eq_true, ite_false] using
          pathPrefix path1 path2 ((path3.append path4).append (writes.append exits))
      · simpa [endMemory, endCPU, refused, early, late] using status
      · have stored : (writeSize m4 (s.reg 11) (total count)).mem = (writeSize m (s.reg 11) (total count)).mem :=
          storeRAM_congr _ _ _ m4Mem
        simpa [endPhysicalRAM, refused, early, late] using bytes.trans (mem5.trans stored)

end Snappy.FrameCompressSize.RISCV64
