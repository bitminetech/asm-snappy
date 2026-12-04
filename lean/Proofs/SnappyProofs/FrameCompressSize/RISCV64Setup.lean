import SnappyProofs.FrameCompressSize.RISCV64Replay
import SnappyProofs.CompressSize.RISCV64Setup

noncomputable section

namespace Snappy.FrameCompressSize.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar
open Snappy.CompressSize.RISCV64 (DecodeProfile CountLoadGrant countWord FetchedRun FetchedRun.append)

private def afterCount (s : CPU) (count : Addr) : CPU := (s.put 12 count).advance 2
private def afterUpper (s : CPU) (count : Addr) : CPU := ((afterCount s count).put 5 65536).advance 2
private def afterLimit (s : CPU) (count : Addr) : CPU :=
  let upper := afterUpper s count
  (upper.put 5 (upper.reg 5 - 1#64)).advance 2

def roundedCPU (s : CPU) (count : Addr) : CPU :=
  let limit := afterLimit s count
  (limit.put 5 (limit.reg 5 + limit.reg 12)).advance 2

theorem rounded_regs (s : CPU) (count : Addr) :
    (roundedCPU s count).reg 5 = firstRound count ∧ (roundedCPU s count).reg 12 = count := by
  simp [roundedCPU, afterLimit, afterUpper, afterCount, CPU.advance, CPU.put, CPU.reg,
    firstRound, BitVec.add_comm]

theorem rounded_pc (s : CPU) (count : Addr) : (roundedCPU s count).pc = s.pc + 8#64 := by
  simp [roundedCPU, afterLimit, afterUpper, afterCount, CPU.advance, CPU.put, BitVec.add_assoc]

theorem rounded_keeps (s : CPU) (count : Addr) {r : Reg} (other : r ≠ 5#5) (notCount : r ≠ 12#5) :
    (roundedCPU s count).reg r = s.reg r := by
  simp [roundedCPU, afterLimit, afterUpper, afterCount, CPU.advance, CPU.put, CPU.reg, other, notCount]

def imageSetup : List Snappy.CompressSize.RISCV64.Site := instructionSites.take 4

private theorem retire_count (m : RegisterMachine) (s : CPU) (memory : Memory)
    (view : RegistersAgree m s) (ram : RAMAgrees memory m)
    (grant : CountLoadGrant m s memory) :
    RegisterRetires m 2 (.C_LD (2, .Cregidx 2, .Cregidx 4)) (afterCount s (countWord memory s)) := by
  let seeded := setNextPC m (s.advance 2).pc
  apply retire_expanded_register_write m s view 2 _
    (.LOAD (16, .Regidx 10, .Regidx 12, false, 8)) 12 (countWord memory s)
  · exact congrArg (fun a => EStateM.Result.ok a seeded) expand_count_load
  · have loaded := execute_LOAD_RAM seeded s memory 10 12 16 .double grant.bare
        (view.next (s.advance 2).pc) ram
    exact loaded grant.ordinaryData grant.physical grant.outsideDevice grant.readable

set_option maxHeartbeats 5000000 in
/-- Fetch and retire every instruction leading up to the first checked add.
The count comes from the ByteList header in Sail's actual mapped RAM. -/
theorem run_fetched_setup (m : RegisterMachine) (s : CPU) (memory : Memory) (base : Addr)
    (start : Stage m m memory s) (pc : s.pc = base) (grant : CountLoadGrant m s memory)
    (code : CallCode m memory base) (profile : DecodeProfile m) (bare : BareMachine m) :
    ∃ final, FetchedRun base m imageSetup final ∧
      Stage m final memory (roundedCPU s (countWord memory s)) ∧ final.mem = m.mem := by
  let loadSite := instructionSites[0]'(by decide)
  let upperSite := instructionSites[1]'(by decide)
  let lowerSite := instructionSites[2]'(by decide)
  let addSite := instructionSites[3]'(by decide)
  let count := countWord memory s
  obtain ⟨m1, path1, stage1, mem1⟩ := register_step code profile bare start
    (site := loadSite) (List.getElem_mem (by decide))
    (by rw [show BitVec.ofNat 64 loadSite.offset = 0#64 by rfl, BitVec.add_zero]; exact pc)
    (retire_count m s memory start.view start.ram grant)
  obtain ⟨m2, path2, stage2, mem2⟩ := register_step code profile bare stage1
    (site := upperSite) (List.getElem_mem (by decide))
    (by simp [upperSite, instructionSites, afterCount, CPU.put, CPU.advance, pc])
    (retire_limit_upper m1 (afterCount s count) stage1.view)
  obtain ⟨m3, path3, stage3, mem3⟩ := register_step code profile bare stage2
    (site := lowerSite) (List.getElem_mem (by decide))
    (by simp [lowerSite, instructionSites, afterCount, CPU.put, CPU.advance, pc, BitVec.add_assoc])
    (retire_limit_subtract m2 (afterUpper s count) stage2.view)
  obtain ⟨m4, path4, stage4, mem4⟩ := register_step code profile bare stage3
    (site := addSite) (List.getElem_mem (by decide))
    (by simp [addSite, instructionSites, afterUpper, afterCount, CPU.put, CPU.advance, pc, BitVec.add_assoc])
    (retire_add_count m3 (afterLimit s count) stage3.view)
  exact ⟨m4, path1.append (path2.append (path3.append path4)), stage4, mem4.trans (mem3.trans (mem2.trans mem1))⟩

end Snappy.FrameCompressSize.RISCV64
