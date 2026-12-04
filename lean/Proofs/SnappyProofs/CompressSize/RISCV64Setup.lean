import SnappyProofs.CompressSize.RISCV64Arithmetic
import SnappyProofs.CompressSize.RISCV64Replay
import SnappyProofs.RISCV64Control
import SnappyProofs.RISCV64Memory

noncomputable section

namespace Snappy.CompressSize.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

def countAddress (s : CPU) : Addr := s.reg 10 + 16

def countWord (m : Memory) (s : CPU) : Addr := m.read64 (countAddress s)

private def afterCount (memory : Memory) (s : CPU) : CPU :=
  (s.put 12 (countWord memory s)).advance 2

private def afterLimitBits (memory : Memory) (s : CPU) : CPU :=
  ((afterCount memory s).put 5 0xffffffffffffffff).advance 2

private def beforeBranch (memory : Memory) (s : CPU) : CPU :=
  ((afterLimitBits memory s).put 5 0xffffffff).advance 4

/-- The setup stores the public payload length and the accepted maximum in
temporary registers, then selects the appropriate instruction suffix. -/
def setupView (memory : Memory) (s : CPU) : CPU :=
  { beforeBranch memory s with
    pc := if 2 ^ 32 ≤ (countWord memory s).toNat then s.pc + 58#64 else s.pc + 12#64 }

structure CountLoadGrant (m : RegisterMachine) (s : CPU) (memory : Memory) : Prop where
  bare : BareMachine (setNextPC m (s.advance 2).pc)
  ordinaryData : ScalarDataRAM (setNextPC m (s.advance 2).pc) (countAddress s) 8
  physical : PhysicalRAM (setNextPC m (s.advance 2).pc) (countAddress s) 8 (.Load .Data)
  outsideDevice : (within_mmio_readable (.Physaddr (countAddress s)) 8).run
    (setNextPC m (s.advance 2).pc) = .ok false (setNextPC m (s.advance 2).pc)
  readable : memory.canRead (countAddress s) 8 = true

private theorem retire_count (m : RegisterMachine) (s : CPU) (memory : Memory)
    (view : RegistersAgree m s) (ram : RAMAgrees memory m)
    (grant : CountLoadGrant m s memory) :
    RegisterRetires m 2 (.C_LD (2, .Cregidx 2, .Cregidx 4)) (afterCount memory s) := by
  let seeded := setNextPC m (s.advance 2).pc
  apply retire_expanded_register_write m s view 2 _
    (.LOAD (16, .Regidx 10, .Regidx 12, false, 8)) 12 (countWord memory s)
  · rfl
  · have loaded := execute_LOAD_RAM seeded s memory 10 12 16 .double grant.bare
        (view.next (s.advance 2).pc) ram
    exact loaded grant.ordinaryData grant.physical grant.outsideDevice grant.readable

private theorem maxUnsigned32 : (((BitVec.ofNat 64 0xffffffffffffffff) >>> 32) : Addr) =
    0xffffffff := by
  decide +kernel

private theorem retire_limit (m : RegisterMachine) (s : CPU) (memory : Memory)
    (view : RegistersAgree m (afterLimitBits memory s)) :
    RegisterRetires m 4 (.SHIFTIOP (32, .Regidx 5, .Regidx 5, .SRLI)) (beforeBranch memory s) := by
  let cpu := afterLimitBits memory s
  have value : (cpu.reg 5 >>> 32) = (0xffffffff : Addr) := by
    have x5 : cpu.reg 5 = 0xffffffffffffffff := by
      simp [cpu, afterLimitBits, CPU.advance, CPU.put, CPU.reg]
    rw [x5]
    exact maxUnsigned32
  apply retire_register_write m cpu view 4 _ 5 0xffffffff
  have shift := run_SHIFTIOP _ cpu (view.next (cpu.advance 4).pc) 5 5 32 .SRLI
  dsimp only at shift
  have same : cpu.reg 5 >>> (32 : BitVec 6).toNat = (0xffffffff : Addr) := value
  rw [same] at shift
  exact shift

private theorem branchCondition (memory : Memory) (s : CPU) :
    branchTaken .BLTU ((beforeBranch memory s).reg 5) ((beforeBranch memory s).reg 12) =
      decide (2 ^ 32 ≤ (countWord memory s).toNat) := by
  have limit : (beforeBranch memory s).reg 5 = 0xffffffff := by
    simp [beforeBranch, afterLimitBits, CPU.advance, CPU.put, CPU.reg]
  have count : (beforeBranch memory s).reg 12 = countWord memory s := by
    simp [beforeBranch, afterLimitBits, afterCount, CPU.advance, CPU.put, CPU.reg, countWord,
      countAddress]
  rw [limit, count]
  unfold branchTaken
  congr 1

set_option maxHeartbeats 3000000 in
/-- The complete decoded entry sequence loads the length, constructs the
32-bit bound, and retires the unsigned branch to the linked path. -/
theorem run_linked_setup (m : RegisterMachine) (s : CPU) (memory : Memory)
    (view : RegistersAgree m s) (ram : RAMAgrees memory m)
    (code : CountLoadGrant m s memory) (profile : DecodeProfile m)
    (branchAligned : Sail.BitVec.access ((beforeBranch memory s).pc + 50#64) 0 = 0#1) :
    ∃ final, (runArithmetic ((sites.take 4).map (fun site =>
      (site.encoding.bytes.length, site.instruction)))).run m = .ok true final ∧
      RegistersAgree final (setupView memory s) ∧
      final.mem = m.mem ∧ SystemRegistersAgree m final := by
  obtain ⟨m1, step1, view1, mem1, sys1⟩ := retire_count m s memory view ram code
  have lit := retire_C_LI m1 (afterCount memory s) view1 5 63
  obtain ⟨m2, step2, view2, mem2, sys2⟩ := lit
  have limitView : RegistersAgree m2 (afterLimitBits memory s) := view2
  obtain ⟨m3, step3, view3, mem3, sys3⟩ := retire_limit m2 s memory limitView
  have sys := sys1.trans (sys2.trans sys3)
  have misa : m3.regs.get? .misa = some 0x800000000014112d :=
    (sys .misa (by unfold IsSystemRegister; decide +kernel)).trans profile.misaValue
  have alignment : Sail.BitVec.access ((beforeBranch memory s).pc + (50#13).signExtend 64) 0 = 0#1 :=
    branchAligned
  have result := retire_BTYPE m3 (beforeBranch memory s) view3 5 12 50 .BLTU
    _ misa (by decide +kernel) alignment
  obtain ⟨final, step4, view4, mem4, sys4⟩ := result
  have resultView : RegistersAgree final (setupView memory s) := by
    rw [branchCondition] at view4
    have success : ((beforeBranch memory s).advance 4).pc = s.pc + 12#64 := by
      simp [beforeBranch, afterLimitBits, afterCount, CPU.advance, CPU.put, BitVec.add_assoc]
    have refused : (beforeBranch memory s).pc + (50 : BitVec 13).signExtend 64 = s.pc + 58#64 := by
      simp [beforeBranch, afterLimitBits, afterCount, CPU.advance, CPU.put, BitVec.add_assoc]
    simpa only [success, refused, decide_eq_true_eq, setupView] using view4
  refine ⟨final, ?_, resultView, mem4.trans (mem3.trans (mem2.trans mem1)), sys.trans sys4⟩
  change (runArithmetic
    [(2, .C_LD (2, .Cregidx 2, .Cregidx 4)), (2, .C_LI (63, .Regidx 5)),
     (4, .SHIFTIOP (32, .Regidx 5, .Regidx 5, .SRLI)),
     (4, .BTYPE (50, .Regidx 12, .Regidx 5, .BLTU))]).run m = _
  simp only [runArithmetic]
  rw [run_bind_ok _ _ _ _ _ step1]
  change (runArithmetic
    [(2, .C_LI (63, .Regidx 5)), (4, .SHIFTIOP (32, .Regidx 5, .Regidx 5, .SRLI)),
     (4, .BTYPE (50, .Regidx 12, .Regidx 5, .BLTU))]).run m1 = _
  simp only [runArithmetic]
  rw [run_bind_ok _ _ _ _ _ step2]
  change (runArithmetic [(4, .SHIFTIOP (32, .Regidx 5, .Regidx 5, .SRLI)),
    (4, .BTYPE (50, .Regidx 12, .Regidx 5, .BLTU))]).run m2 = _
  simp only [runArithmetic]
  rw [run_bind_ok _ _ _ _ _ step3]
  change (runArithmetic [(4, .BTYPE (50, .Regidx 12, .Regidx 5, .BLTU))]).run m3 = _
  simp only [runArithmetic]
  rw [run_bind_ok _ _ _ _ _ step4]
  try rfl

set_option maxHeartbeats 3500000 in
/-- Every entry instruction is fetched from its actual linked address,
including the compressed count load and the public unsigned branch. -/
theorem run_fetched_setup (m : RegisterMachine) (s : CPU) (memory : Memory)
    (view : RegistersAgree m s) (ram : RAMAgrees memory m)
    (grant : CountLoadGrant m s memory) (profile : DecodeProfile m)
    (bare : BareMachine m) (code : CallCode m memory s.pc) :
    ∃ final, FetchedRun s.pc m imagePrefix final ∧
      RegistersAgree final (setupView memory s) ∧ final.mem = m.mem ∧ SystemRegistersAgree m final := by
  let loadSite := sites[0]'(by decide)
  let limitSite := sites[1]'(by decide)
  let shiftSite := sites[2]'(by decide)
  let branchSite := sites[3]'(by decide)
  let refusedSite := sites[20]'(by decide)
  obtain ⟨m1, step1, view1, mem1, sys1⟩ := retire_count m s memory view ram grant
  obtain ⟨m2, step2, view2, mem2, sys2⟩ := retire_C_LI m1 (afterCount memory s) view1 5 63
  have limitView : RegistersAgree m2 (afterLimitBits memory s) := view2
  obtain ⟨m3, step3, view3, mem3, sys3⟩ := retire_limit m2 s memory limitView
  have same2 := sys1.trans sys2
  have same3 := same2.trans sys3
  have branchTarget : (beforeBranch memory s).pc + (50 : BitVec 13).signExtend 64 = s.pc + 58#64 := by
    simp [beforeBranch, afterLimitBits, afterCount, CPU.advance, CPU.put, BitVec.add_assoc]
  have branchAligned : Sail.BitVec.access ((beforeBranch memory s).pc + (50 : BitVec 13).signExtend 64)
      0 = 0#1 := by
    rw [branchTarget]
    exact code.aligned refusedSite (List.getElem_mem (by decide))
  have misa := (profile.after same3).misaValue
  obtain ⟨final, step4, view4, mem4, sys4⟩ := retire_BTYPE m3 (beforeBranch memory s) view3
    5 12 50 .BLTU _ misa (by decide +kernel) branchAligned
  have resultView : RegistersAgree final (setupView memory s) := by
    rw [branchCondition] at view4
    have success : ((beforeBranch memory s).advance 4).pc = s.pc + 12#64 := by
      simp [beforeBranch, afterLimitBits, afterCount, CPU.advance, CPU.put, BitVec.add_assoc]
    simpa only [success, branchTarget, decide_eq_true_eq, setupView] using view4
  have pc0 : m.regs.get? .PC = some (s.pc + BitVec.ofNat 64 loadSite.offset) := by
    change m.regs.get? .PC = some (s.pc + 0#64)
    simpa using view.pc
  have pc1 : m1.regs.get? .PC = some (s.pc + BitVec.ofNat 64 limitSite.offset) := view1.pc
  have pc2 : m2.regs.get? .PC = some (s.pc + BitVec.ofNat 64 shiftSite.offset) := by
    change m2.regs.get? .PC = some (s.pc + 4#64)
    simpa [afterLimitBits, afterCount, CPU.advance, CPU.put, BitVec.add_assoc] using limitView.pc
  have pc3 : m3.regs.get? .PC = some (s.pc + BitVec.ofNat 64 branchSite.offset) := by
    change m3.regs.get? .PC = some (s.pc + 8#64)
    simpa [beforeBranch, afterLimitBits, afterCount, CPU.advance, CPU.put, BitVec.add_assoc] using view3.pc
  have ramAt {later : RegisterMachine} (mem : later.mem = m.mem) : RAMAgrees memory later := by
    intro addr mapped
    rw [mem]
    exact ram addr mapped
  have fetch1 := fetch_step code profile bare (fun _ _ => rfl) ram
    (List.getElem_mem (by decide)) pc0 step1
  have fetch2 := fetch_step code profile bare sys1 (ramAt mem1)
    (List.getElem_mem (by decide)) pc1 step2
  have fetch3 := fetch_step code profile bare same2 (ramAt (mem2.trans mem1))
    (List.getElem_mem (by decide)) pc2 step3
  have fetch4 := fetch_step code profile bare same3 (ramAt (mem3.trans (mem2.trans mem1)))
    (List.getElem_mem (by decide)) pc3 step4
  exact ⟨final, FetchedRun.step pc0 fetch1 (FetchedRun.step pc1 fetch2
      (FetchedRun.step pc2 fetch3 (FetchedRun.step pc3 fetch4 (FetchedRun.done s.pc final)))),
    resultView, mem4.trans (mem3.trans (mem2.trans mem1)), same3.trans sys4⟩

theorem setup_preserves (memory : Memory) (s : CPU) (r : Reg) (t0 : r ≠ 5) (a2 : r ≠ 12) :
    (setupView memory s).reg r = s.reg r := by
  have notFive : r ≠ 5#5 := t0
  have notTwelve : r ≠ 12#5 := a2
  simp [setupView, beforeBranch, afterLimitBits, afterCount, CPU.advance, CPU.put, CPU.reg,
    notFive, notTwelve]

theorem setup_count (memory : Memory) (s : CPU) :
    (setupView memory s).reg 12 = countWord memory s := by
  simp [setupView, beforeBranch, afterLimitBits, afterCount, CPU.advance, CPU.put, CPU.reg]

end Snappy.CompressSize.RISCV64
