import SnappyProofs.CompressBlock.X86_64SaveStack
import SnappyProofs.CompressBlock.X86_64StackMemory

namespace Snappy.CompressBlock.X86_64

open X86

def saveBankState (s : Cpu) : Cpu :=
  pushState (pushState (pushState (pushState (pushState (pushState
      s .rbx 1) .rbp 1) .r12 2) .r13 2) .r14 2) .r15 2

def stackPrivate (s : Cpu) (address : Val) : Prop := ContainsByte (s.regs.rsp - 56#64) 56 address

def callSaveWords (s : Cpu) : List (Val × Val) :=
  [(s.regs.rsp - 8#64, s.regs.rbx),
   (s.regs.rsp - 16#64, s.regs.rbp),
   (s.regs.rsp - 24#64, s.regs.r12),
   (s.regs.rsp - 32#64, s.regs.r13),
   (s.regs.rsp - 40#64, s.regs.r14),
   (s.regs.rsp - 48#64, s.regs.r15)]

def saveWords (m : Mem) (words : List (Val × Val)) : Mem :=
  words.foldl (fun current word => current.writeSize .q word.1 word.2) m

theorem stack_slot {s : Cpu} {depth j : Nat} (inside : depth < 7) (byte : j < 8) :
    stackPrivate s (s.regs.rsp - BitVec.ofNat 64 (8 * (depth + 1)) + BitVec.ofNat 64 j) := by
  have room : 8 * (depth + 1) ≤ 56 := by omega
  refine ⟨56 - 8 * (depth + 1) + j, by omega, ?_⟩
  rw [← BitVec.ofNat_add_ofNat, ← BitVec.ofNat_sub_ofNat_of_le 56 (8 * (depth + 1)) (by omega) room]
  change s.regs.rsp - BitVec.ofNat 64 (8 * (depth + 1)) + BitVec.ofNat 64 j =
    s.regs.rsp - 56#64 + (56#64 - BitVec.ofNat 64 (8 * (depth + 1)) + BitVec.ofNat 64 j)
  bv_omega

private theorem push_mem (s : Cpu) (reg : GPR) (len : Nat) :
    (pushState s reg len).mem = s.mem.writeSize .q (s.regs.rsp - 8#64) (s.regs.get reg) := rfl

private theorem push_sp (s : Cpu) (reg : GPR) (len : Nat) :
    (pushState s reg len).regs.rsp = s.regs.rsp - 8#64 := rfl

private theorem push_other {s : Cpu} (saved reg : GPR) (len : Nat) (other : reg ≠ .rsp) :
    (pushState s saved len).regs.get reg = s.regs.get reg := by
  cases reg <;> simp [Regs.get, pushState, Regs.set] at other ⊢

private theorem grow_stack (sp used : Val) :
    sp - used - 8#64 = sp - (used + 8#64) := by bv_omega

set_option maxHeartbeats 4000000 in
theorem savedMemory (s : Cpu) : (saveBankState s).mem = saveWords s.mem (callSaveWords s) := by
  let a1 := pushState s .rbx 1
  let a2 := pushState a1 .rbp 1
  let a3 := pushState a2 .r12 2
  let a4 := pushState a3 .r13 2
  let a5 := pushState a4 .r14 2
  let a6 := pushState a5 .r15 2
  have sp1 : a1.regs.rsp = s.regs.rsp - 8#64 := by
    rfl
  have sp2 : a2.regs.rsp = s.regs.rsp - 16#64 := by
    have stepSP := push_sp a1 .rbp 1
    change a2.regs.rsp = _ at stepSP
    rw [stepSP, sp1, grow_stack]
    rfl
  have sp3 : a3.regs.rsp = s.regs.rsp - 24#64 := by
    have stepSP := push_sp a2 .r12 2
    change a3.regs.rsp = _ at stepSP
    rw [stepSP, sp2, grow_stack]
    rfl
  have sp4 : a4.regs.rsp = s.regs.rsp - 32#64 := by
    have stepSP := push_sp a3 .r13 2
    change a4.regs.rsp = _ at stepSP
    rw [stepSP, sp3, grow_stack]
    rfl
  have sp5 : a5.regs.rsp = s.regs.rsp - 40#64 := by
    have stepSP := push_sp a4 .r14 2
    change a5.regs.rsp = _ at stepSP
    rw [stepSP, sp4, grow_stack]
    rfl
  have reg1 : a1.regs.get .rbp = s.regs.rbp := by
    simp only [a1, push_other _ .rbp _ (by decide : GPR.rbp ≠ .rsp)]
    rfl
  have reg2 : a2.regs.get .r12 = s.regs.r12 := by
    simp only [a1, a2, push_other _ .r12 _ (by decide : GPR.r12 ≠ .rsp)]
    rfl
  have reg3 : a3.regs.get .r13 = s.regs.r13 := by
    simp only [a1, a2, a3, push_other _ .r13 _ (by decide : GPR.r13 ≠ .rsp)]
    rfl
  have reg4 : a4.regs.get .r14 = s.regs.r14 := by
    simp only [a1, a2, a3, a4, push_other _ .r14 _ (by decide : GPR.r14 ≠ .rsp)]
    rfl
  have reg5 : a5.regs.get .r15 = s.regs.r15 := by
    simp only [a1, a2, a3, a4, a5, push_other _ .r15 _ (by decide : GPR.r15 ≠ .rsp)]
    rfl
  have mem1 : a1.mem = s.mem.writeSize .q (s.regs.rsp - 8#64) s.regs.rbx := by
    rfl
  have mem2 : a2.mem = a1.mem.writeSize .q (s.regs.rsp - 16#64) s.regs.rbp := by
    have wrote := push_mem a1 .rbp 1
    change a2.mem = _ at wrote
    rw [wrote, sp1, reg1, grow_stack]
    rfl
  have mem3 : a3.mem = a2.mem.writeSize .q (s.regs.rsp - 24#64) s.regs.r12 := by
    have wrote := push_mem a2 .r12 2
    change a3.mem = _ at wrote
    rw [wrote, sp2, reg2, grow_stack]
    rfl
  have mem4 : a4.mem = a3.mem.writeSize .q (s.regs.rsp - 32#64) s.regs.r13 := by
    have wrote := push_mem a3 .r13 2
    change a4.mem = _ at wrote
    rw [wrote, sp3, reg3, grow_stack]
    rfl
  have mem5 : a5.mem = a4.mem.writeSize .q (s.regs.rsp - 40#64) s.regs.r14 := by
    have wrote := push_mem a4 .r14 2
    change a5.mem = _ at wrote
    rw [wrote, sp4, reg4, grow_stack]
    rfl
  have mem6 : a6.mem = a5.mem.writeSize .q (s.regs.rsp - 48#64) s.regs.r15 := by
    have wrote := push_mem a5 .r15 2
    change a6.mem = _ at wrote
    rw [wrote, sp5, reg5, grow_stack]
    rfl
  change a6.mem = _
  rw [mem6, mem5, mem4, mem3, mem2, mem1]
  rfl

private theorem saves_outside (m : Mem) (words : List (Val × Val)) (address : Val)
    (outside : ∀ pair ∈ words, ¬ContainsByte pair.1 8 address) :
    (saveWords m words).read address = m.read address := by
  induction words generalizing m with
  | nil => rfl
  | cons pair rest ih =>
    change (saveWords (m.writeSize .q pair.1 pair.2) rest).read address = _
    rw [ih _ (fun p member => outside p (List.mem_cons_of_mem _ member))]
    exact preserve_read_outside_writeN _ _ _ _ _ (outside _ (List.mem_cons_self ..))

theorem saves_only_stack (s : Cpu) (address : Val) (outside : ¬stackPrivate s address) :
    (saveBankState s).mem.read address = s.mem.read address := by
  rw [savedMemory]
  apply saves_outside
  intro pair member
  rintro ⟨digit, hi, atByte⟩
  apply outside
  simp only [callSaveWords, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rw [atByte]
  · exact stack_slot (depth := 0) (by decide) hi
  · exact stack_slot (depth := 1) (by decide) hi
  · exact stack_slot (depth := 2) (by decide) hi
  · exact stack_slot (depth := 3) (by decide) hi
  · exact stack_slot (depth := 4) (by decide) hi
  · exact stack_slot (depth := 5) (by decide) hi

theorem saves_preserve_word (s : Cpu) (address : Val)
    (outside : ∀ i < 8, ¬stackPrivate s (address + BitVec.ofNat 64 i)) :
    (saveBankState s).mem.readSize .q address = s.mem.readSize .q address :=
  readWord_stable (fun i hi => saves_only_stack s _ (outside i hi))

end Snappy.CompressBlock.X86_64
