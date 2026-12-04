import SnappyProofs.CompressBlock.RISCV64Trace
import SnappyProofs.CompressBlock.RISCV64Setup
import SnappyProofs.CompressBlock.TableCapacity

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event pcEven_offset)

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) :
    (s.advance n).reg r = s.reg r := rfl

@[simp] private theorem reg_changePC (s : CPU) (a : Addr) (r : Reg) :
    ({s with pc := a} : CPU).reg r = s.reg r := rfl

private def maximum : Site := ⟨50, .compressed 0x6291, .C_LUI (4, .Regidx 5)⟩
private def atCapacity : Site := ⟨52, .base 0x0053f763, .BTYPE (14, .Regidx 5, .Regidx 7, .BGEU)⟩
private def fitsLength : Site := ⟨56, .base 0x0123f563, .BTYPE (10, .Regidx 18, .Regidx 7, .BGEU)⟩
private def doubleEntries : Site := ⟨60, .compressed 0x0386, .C_SLLI (1, .Regidx 7)⟩
private def decreaseShift : Site := ⟨62, .compressed 0x1b7d, .C_ADDI (-1, .Regidx 22)⟩
private def sizeAgain : Site := ⟨64, .compressed 0xbfcd, .C_J (-7)⟩

theorem retire_C_LUI_exact (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s)
    (dst : Reg) (imm : BitVec 6) :
    let value := ((imm.signExtend 20) ++ 0#12).signExtend 64
    RegisterRetires m 2 (.C_LUI (imm, .Regidx dst)) ((s.put dst value).advance 2) := by
  dsimp only
  apply retire_expanded_register_write m s regs 2 _ (.UTYPE (imm.signExtend 20, .Regidx dst, .LUI))
  · rfl
  · change (execute_UTYPE (imm.signExtend 20) (.Regidx dst) .LUI).run (setNextPC m (s.advance 2).pc) = _
    simp [execute_UTYPE, run_map, run_writeGpr, sign_extend, Sail.BitVec.signExtend, RETIRE_SUCCESS]

structure SizeRegs (cpu : CPU) (k : Nat) : Prop where
  entries : cpu.reg 7 = BitVec.ofNat 64 (tableCapacity k)
  shift : cpu.reg 22 = BitVec.ofNat 64 (tableShift k)

def SizeUntouched (r : Reg) : Prop := r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 22

def sizeRoundRows (length level : Nat) : List (Nat × Nat) :=
  [(50, 2), (52, 4)] ++ if level = 6 then [] else
    [(56, 4)] ++ if length ≤ tableCapacity level then [] else [(60, 2), (62, 2), (64, 2)]

def sizeRoundTrace (code : Addr) (length level : Nat) : List Event :=
  (sizeRoundRows length level).map (fun (offset, width) => Snappy.ReadLength.RISCV64.site code offset width)

structure SizeDiff (start : Call) (before after : Cursor start) (trace : List Event) (level : Nat) : Prop where
  run : Path image start.code trace before.machine after.machine
  bound : trace.length ≤ 6
  same : ∀ r, SizeUntouched r → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory
  exactTrace : trace = sizeRoundTrace start.code start.input.length level

private theorem shifted_entries (k : Nat) (within : k < 6) :
    BitVec.ofNat 64 (tableCapacity k) <<< 1 = BitVec.ofNat 64 (tableCapacity (k + 1)) := by
  rw [tableCapacity_succ]
  apply BitVec.eq_of_toNat_eq
  have fits := (tableCapacity_bounds (k := k) (by omega)).2
  have below : tableCapacity k < 2 ^ 64 := by omega
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt below, Nat.shiftLeft_eq]

private theorem shifted_hash (k : Nat) (within : k < 6) :
    BitVec.ofNat 64 (tableShift k) + (-1#64) = BitVec.ofNat 64 (tableShift (k + 1)) := by
  have eq : tableShift (k + 1) + 1 = tableShift k := by unfold tableShift; omega
  have bit : BitVec.ofNat 64 (tableShift k) = BitVec.ofNat 64 (tableShift (k + 1)) + 1#64 := by
    change _ = BitVec.ofNat 64 (tableShift (k + 1)) + BitVec.ofNat 64 1
    rw [BitVec.ofNat_add_ofNat, eq]
  rw [bit]
  bv_omega

theorem sizeRound {start : Call} (entry : Entry image start) (a : Cursor start) {k : Nat}
    (within : k ≤ 6) (pc : a.cpu.pc = start.code + 50#64) (values : SizeRegs a.cpu k)
    (length : (a.cpu.reg 18).toNat = start.input.length) :
    ∃ after : Cursor start, ∃ trace, SizeDiff start a after trace k ∧
      ((after.cpu.pc = start.code + 66#64 ∧ SizeRegs after.cpu k ∧
        (start.input.length ≤ tableCapacity k ∨ k = 6)) ∨
      (after.cpu.pc = start.code + 50#64 ∧ SizeRegs after.cpu (k + 1) ∧
        k < 6 ∧ tableCapacity k < start.input.length)) := by
  have cap := (tableCapacity_bounds within).2
  have capFit : tableCapacity k < 2 ^ 64 := by omega
  have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
  have alignedExit : Sail.BitVec.access (start.code + 66#64) 0 = 0#1 := by
    apply pcEven_offset even
    decide
  have alignedLoop : Sail.BitVec.access (start.code + 50#64) 0 = 0#1 := by
    apply pcEven_offset even
    decide
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry (site := maximum) rfl pc
    (retire_C_LUI_exact _ _ a.registers 5 4)
  have bPC : b.cpu.pc = start.code + 52#64 := by simp only [bCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]; rfl
  have bKeep (r : Reg) (other : r ≠ 5) : b.cpu.reg r = a.cpu.reg r := by
    by_cases zero : r = (0 : Reg)
    · subst r; rw [reg_zero, reg_zero]
    · simp only [bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right other]
  have bEntries : b.cpu.reg 7 = BitVec.ofNat 64 (tableCapacity k) := (bKeep 7 (by decide)).trans values.entries
  have bMax : b.cpu.reg 5 = 16384#64 := by simp [bCPU, reg_put]
  have bExit : Sail.BitVec.access (b.cpu.pc + (14 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [bPC, BitVec.add_assoc]
    exact alignedExit
  obtain ⟨c, p1, cCPU, cMem⟩ := b.branch entry (site := atCapacity) rfl bPC 7 5 14 .BGEU ⟨rfl, rfl⟩ bExit
  have cKeep (r : Reg) : c.cpu.reg r = b.cpu.reg r := by rw [cCPU]; rfl
  have e0 : observed a.cpu maximum = Snappy.ReadLength.RISCV64.site start.code 50 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]; rfl
  have e1 : observed b.cpu atCapacity = Snappy.ReadLength.RISCV64.site start.code 52 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]; rfl
  by_cases maximumLevel : k = 6
  · have taken : branchTaken .BGEU (b.cpu.reg 7) (b.cpu.reg 5) = true := by
      rw [bEntries, bMax, maximumLevel, tableCapacity_cap]
      decide
    have done : c.cpu.pc = start.code + 66#64 := by
      rw [cCPU, taken, bPC]
      change start.code + 52#64 + 14#64 = _
      bv_omega
    refine ⟨c, _, ⟨.next (e0 ▸ p0) (.next (e1 ▸ p1) (.done _)), by simp, ?_, cMem.trans bMem, ?_⟩,
      .inl ⟨done, ?_, .inr maximumLevel⟩⟩
    · intro r saved; exact (cKeep r).trans (bKeep r saved.1)
    · simp [sizeRoundTrace, sizeRoundRows, maximumLevel]
    · exact ⟨(cKeep 7).trans bEntries, (cKeep 22).trans ((bKeep 22 (by decide)).trans values.shift)⟩
  · have below : tableCapacity k < 16384 := by
      have chk : ∀ j < 6, tableCapacity j < 16384 := by
        intro j bound
        have choices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact chk k (by omega)
    have off : branchTaken .BGEU (b.cpu.reg 7) (b.cpu.reg 5) = false := by
      rw [bEntries, bMax]
      simp only [branchTaken, BitVec.toNat_ofNat, Nat.mod_eq_of_lt capFit]
      exact decide_eq_false (by omega)
    have cPC : c.cpu.pc = start.code + 56#64 := by
      simp only [cCPU, off, Bool.false_eq_true, ↓reduceIte, CPU.advance, bPC, BitVec.add_assoc]
      rfl
    have cExit : Sail.BitVec.access (c.cpu.pc + (10 : BitVec 13).signExtend 64) 0 = 0#1 := by
      rw [cPC, BitVec.add_assoc]
      exact alignedExit
    obtain ⟨d, p2, dCPU, dMem⟩ := c.branch entry (site := fitsLength) rfl cPC 7 18 10 .BGEU ⟨rfl, rfl⟩ cExit
    have dKeep (r : Reg) : d.cpu.reg r = c.cpu.reg r := by rw [dCPU]; rfl
    have cLength : (c.cpu.reg 18).toNat = start.input.length := by rw [cKeep, bKeep 18 (by decide), length]
    have cEntries : c.cpu.reg 7 = BitVec.ofNat 64 (tableCapacity k) := (cKeep 7).trans bEntries
    have choice : branchTaken .BGEU (c.cpu.reg 7) (c.cpu.reg 18) =
        decide (start.input.length ≤ tableCapacity k) := by
      rw [branchTaken, cLength, cEntries, BitVec.toNat_ofNat, Nat.mod_eq_of_lt capFit]
    have e2 : observed c.cpu fitsLength = Snappy.ReadLength.RISCV64.site start.code 56 4 := by
      unfold observed Snappy.ReadLength.RISCV64.site
      rw [cPC]; rfl
    by_cases enough : start.input.length ≤ tableCapacity k
    · have done : d.cpu.pc = start.code + 66#64 := by
        rw [dCPU, choice, decide_eq_true enough, cPC]
        change start.code + 56#64 + 10#64 = _
        bv_omega
      refine ⟨d, _, ⟨.next (e0 ▸ p0) (.next (e1 ▸ p1) (.next (e2 ▸ p2) (.done _))),
        by simp, ?_, dMem.trans (cMem.trans bMem), ?_⟩,
        .inl ⟨done, ?_, .inl enough⟩⟩
      · intro r saved; exact (dKeep r).trans ((cKeep r).trans (bKeep r saved.1))
      · simp [sizeRoundTrace, sizeRoundRows, maximumLevel, enough]
      · exact ⟨(dKeep 7).trans cEntries, (dKeep 22).trans ((cKeep 22).trans ((bKeep 22 (by decide)).trans values.shift))⟩
    · have dPC : d.cpu.pc = start.code + 60#64 := by
        simp only [dCPU, choice, decide_eq_false enough, Bool.false_eq_true, ↓reduceIte,
          CPU.advance, cPC, BitVec.add_assoc]
        rfl
      obtain ⟨e, p3, eCPU, eMem⟩ := d.regStep entry (site := doubleEntries) rfl dPC
        (retire_C_SLLI_exact _ _ d.registers 7 1)
      have ePC : e.cpu.pc = start.code + 62#64 := by simp only [eCPU, CPU.advance, pc_put, dPC, BitVec.add_assoc]; rfl
      obtain ⟨f, p4, fCPU, fMem⟩ := e.regStep entry (site := decreaseShift) rfl ePC
        (retire_C_ADDI_exact _ _ e.registers 22 (-1))
      have fPC : f.cpu.pc = start.code + 64#64 := by simp only [fCPU, CPU.advance, pc_put, ePC, BitVec.add_assoc]; rfl
      have target : f.cpu.pc + (jumpImmediate (-7)).signExtend 64 = start.code + 50#64 := by
        rw [fPC]
        change start.code + 64#64 + (-14#64) = _
        bv_omega
      have fAligned : Sail.BitVec.access (f.cpu.pc + (jumpImmediate (-7)).signExtend 64) 0 = 0#1 := by
        rw [target]
        exact alignedLoop
      have checked : siteAt sizeAgain.offset = some sizeAgain := rfl
      obtain ⟨g, p5, gCPU, gMem⟩ := f.jump entry (site := sizeAgain) checked fPC (-7) ⟨rfl, rfl⟩ fAligned
      have gKeep (r : Reg) : g.cpu.reg r = f.cpu.reg r :=
        (congrArg (fun cpu : CPU => cpu.reg r) gCPU).trans (reg_changePC f.cpu _ r)
      have t3 : observed d.cpu doubleEntries = Snappy.ReadLength.RISCV64.site start.code 60 2 := by
        unfold observed Snappy.ReadLength.RISCV64.site
        rw [dPC]; rfl
      have t4 : observed e.cpu decreaseShift = Snappy.ReadLength.RISCV64.site start.code 62 2 := by
        unfold observed Snappy.ReadLength.RISCV64.site
        rw [ePC]; rfl
      have t5 : observed f.cpu sizeAgain = Snappy.ReadLength.RISCV64.site start.code 64 2 := by
        unfold observed Snappy.ReadLength.RISCV64.site
        rw [fPC]; rfl
      refine ⟨g, _, ⟨.next (e0 ▸ p0) (.next (e1 ▸ p1) (.next (e2 ▸ p2) (.next (t3 ▸ p3)
        (.next (t4 ▸ p4) (.next (t5 ▸ p5) (.done _)))))), by simp, ?_,
        gMem.trans (fMem.trans (eMem.trans (dMem.trans (cMem.trans bMem)))), ?_⟩,
        .inr ⟨by rw [gCPU]; exact target, ?_, by omega, by omega⟩⟩
      · intro r saved
        obtain ⟨x, y, z⟩ := saved
        by_cases zero : r = (0 : Reg)
        · subst r; rw [reg_zero, reg_zero]
        · simp only [gKeep, fCPU, eCPU, reg_advance, reg_put, ite_eq_right zero,
            ite_eq_right y, ite_eq_right z, dKeep, cKeep, bKeep r x]
      · simp [sizeRoundTrace, sizeRoundRows, maximumLevel, enough]
      · refine ⟨?_, ?_⟩
        · have entries : c.cpu.reg 7#5 = BitVec.ofNat 64 (tableCapacity k) := cEntries
          simpa [gKeep, fCPU, eCPU, reg_put, dKeep, entries] using shifted_entries k (by omega)
        · have keep22 : d.cpu.reg 22 = a.cpu.reg 22 := by rw [dKeep, cKeep, bKeep 22 (by decide)]
          simp only [gKeep, fCPU, reg_advance, reg_put, ite_true]
          have prior : e.cpu.reg 22 = BitVec.ofNat 64 (tableShift k) := by
            simpa [eCPU, reg_put] using keep22.trans values.shift
          rw [prior]
          exact shifted_hash k (by omega)

theorem SizeDiff.owns {start : Call} {a b : Cursor start} {trace : List Event} {level : Nat}
    (round : SizeDiff start a b trace level) (past : List Event) :
    Snappy.UncompressBlock.RISCV64.OwnsEvents (fun a => Borrowed start a 1) past trace := by
  rw [round.exactTrace]
  exact ownsInstructions start.code (sizeRoundRows start.input.length level) _ past

end Snappy.CompressBlock.RISCV64
