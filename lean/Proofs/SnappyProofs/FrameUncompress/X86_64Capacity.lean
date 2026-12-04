import SnappyProofs.FrameUncompress.X86_64ArgumentValues

namespace Snappy.FrameUncompress.X86_64

open X86

def compareWords (s : Cpu) (length : Nat) (left right : Val) : Cpu :=
  (s.setFlags (Flags.sub .q left right s.flags)).setRip (s.rip + BitVec.ofNat 64 length)

theorem compareWordRegs (s : Cpu) (live : s.ms = none) (left right : GPR) (length : Nat) :
    step ⟨.bin .cmp .q (.reg left) (.reg right), length⟩ s =
      compareWords s length (s.regs.get left) (s.regs.get right) := by
  simp [step, Cpu.stopped, live, compareWords, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg]

theorem carryOfSub (a b : Val) (flags : Flags) :
    (Flags.sub .q a b flags).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Value.uval]

theorem rejectCapacity (capacity declared : Val) :
    (capacity.toNat < 24 ∨ (capacity - 24#64).toNat < declared.toNat) ↔ capacity.toNat < 24 + declared.toNat := by
  by_cases small : capacity.toNat < 24
  · simp [small, show capacity.toNat < 24 + declared.toNat by omega]
  · have enough : (24#64).toNat ≤ capacity.toNat := by change 24 ≤ capacity.toNat; omega
    rw [BitVec.toNat_sub_of_le enough]
    change (capacity.toNat < 24 ∨ capacity.toNat - 24 < declared.toNat) ↔ _
    omega

theorem branchEffect (s : Cpu) (live : s.ms = none) (condition : Cc) (delta : Val) (length : Nat)
    (destination : canonical (s.rip + BitVec.ofNat 64 length + delta) = true) :
    step ⟨.jcc condition delta, length⟩ s =
      s.setRip (if condition.eval s.flags then s.rip + BitVec.ofNat 64 length + delta
        else s.rip + BitVec.ofNat 64 length) := by
  simp [step, Cpu.stopped, live, Cpu.setRipChecked, destination, Cpu.setRip]
  split <;> rfl

theorem canonicalWrapperOffset {start : Invocation} (entry : Entry start) {offset : Nat} (inside : offset < 567) :
    canonical (start.place.code + BitVec.ofNat 64 offset) = true := by
  have member : start.place.wrapperCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
  have valid := entry.codeValid member
  exact valid.2 offset inside

def subtractHeader (s : Cpu) : Cpu :=
  move (s.setFlags (Flags.sub .q s.regs.rax 24#64 s.flags)) 4 .q .rax (s.regs.rax - 24#64)

def checkWidth (s : Cpu) : Cpu := compareWords s 3 s.regs.rax s.regs.r13

def zeroIndex (r : GPR) : Instr := ⟨.bin .xor .d (.reg r) (.reg r), if r = .r15 then 3 else 2⟩

theorem zeroIndexEffect (s : Cpu) (live : s.ms = none) (r : GPR) :
    (step (zeroIndex r) s).regs.get r = 0#64 ∧
    (step (zeroIndex r) s).mem = s.mem ∧ (step (zeroIndex r) s).ms = none := by
  simp [zeroIndex, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Value.writeView]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 13000000 in
theorem checkedCapacity :
    CheckedRow 40 ⟨.bin .sub .q (.reg .rax) (.imm 24), 4⟩ ∧
    CheckedRow 44 ⟨.jcc .b 455, 6⟩ ∧
    CheckedRow 50 ⟨.bin .cmp .q (.reg .rax) (.reg .r13), 3⟩ ∧
    CheckedRow 53 ⟨.jcc .b 446, 6⟩ ∧
    CheckedRow 59 (zeroIndex .r15) ∧ CheckedRow 62 (zeroIndex .rbp) := by
  decide +kernel

end Snappy.FrameUncompress.X86_64
