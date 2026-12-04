import SnappyProofs.CompressBlock.X86_64Prologue

namespace Snappy.CompressBlock.X86_64

open X86

def callerStackMem (s : Cpu) : Mem :=
  (saveWords s.mem (callSaveWords s)).writeSize .q (s.regs.rsp - 56#64) s.regs.rdx

structure SavedCallerRegisters (m : Mem) (s : Cpu) : Prop where
  rbx : m.readSize .q (s.regs.rsp - 8#64) = s.regs.rbx
  rbp : m.readSize .q (s.regs.rsp - 16#64) = s.regs.rbp
  r12 : m.readSize .q (s.regs.rsp - 24#64) = s.regs.r12
  r13 : m.readSize .q (s.regs.rsp - 32#64) = s.regs.r13
  r14 : m.readSize .q (s.regs.rsp - 40#64) = s.regs.r14
  r15 : m.readSize .q (s.regs.rsp - 48#64) = s.regs.r15

private theorem separateStackWords (sp : Val) (i j : Nat)
    (fitsI : i < 7) (fitsJ : j < 7) (different : i ≠ j) :
    ∀ a < 8, ¬ContainsByte (sp - BitVec.ofNat 64 (8 * (i + 1))) 8
      (sp - BitVec.ofNat 64 (8 * (j + 1)) + BitVec.ofNat 64 a) := by
  intro a ha
  rintro ⟨b, hb, eq⟩
  have shift (d k : Nat) (hd : d < 7) :
      sp - BitVec.ofNat 64 (8 * (d + 1)) + BitVec.ofNat 64 k =
        (sp - 56#64) + BitVec.ofNat 64 (56 - 8 * (d + 1) + k) := by
    rw [← BitVec.ofNat_add_ofNat, ← BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
    bv_omega
  rw [shift j _ fitsJ, shift i _ fitsI] at eq
  have nums := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp eq)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 56 - 8 * (j + 1) + a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 56 - 8 * (i + 1) + b < 2 ^ 64)] at nums
  omega

private theorem later_save_keeps (m : Mem) (sp v : Val) (i j : Nat)
    (hi : i < 7) (hj : j < 7) (neq : i ≠ j) :
    (m.writeSize .q (sp - BitVec.ofNat 64 (8 * (i + 1))) v).readSize .q
      (sp - BitVec.ofNat 64 (8 * (j + 1))) = m.readSize .q (sp - BitVec.ofNat 64 (8 * (j + 1))) :=
  word_write_frame (separateStackWords sp i j hi hj neq)

private theorem saved_rbx (s : Cpu) :
    (callerStackMem s).readSize .q (s.regs.rsp - 8#64) = s.regs.rbx := by
  simp only [callerStackMem, saveWords, callSaveWords, List.foldl_cons, List.foldl_nil]
  have same6 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 56#64) v).readSize .q (s.regs.rsp - 8#64) =
        m.readSize .q (s.regs.rsp - 8#64) :=
    later_save_keeps m s.regs.rsp v 6 0 (by decide) (by decide) (by decide)
  rw [same6]
  have same5 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 48#64) v).readSize .q (s.regs.rsp - 8#64) =
        m.readSize .q (s.regs.rsp - 8#64) :=
    later_save_keeps m s.regs.rsp v 5 0 (by decide) (by decide) (by decide)
  rw [same5]
  have same4 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 40#64) v).readSize .q (s.regs.rsp - 8#64) =
        m.readSize .q (s.regs.rsp - 8#64) :=
    later_save_keeps m s.regs.rsp v 4 0 (by decide) (by decide) (by decide)
  rw [same4]
  have same3 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 32#64) v).readSize .q (s.regs.rsp - 8#64) =
        m.readSize .q (s.regs.rsp - 8#64) :=
    later_save_keeps m s.regs.rsp v 3 0 (by decide) (by decide) (by decide)
  rw [same3]
  have same2 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 24#64) v).readSize .q (s.regs.rsp - 8#64) =
        m.readSize .q (s.regs.rsp - 8#64) :=
    later_save_keeps m s.regs.rsp v 2 0 (by decide) (by decide) (by decide)
  rw [same2]
  have same1 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 16#64) v).readSize .q (s.regs.rsp - 8#64) =
        m.readSize .q (s.regs.rsp - 8#64) :=
    later_save_keeps m s.regs.rsp v 1 0 (by decide) (by decide) (by decide)
  rw [same1]
  rw [read_saved_word]

private theorem saved_rbp (s : Cpu) :
    (callerStackMem s).readSize .q (s.regs.rsp - 16#64) = s.regs.rbp := by
  simp only [callerStackMem, saveWords, callSaveWords, List.foldl_cons, List.foldl_nil]
  have same6 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 56#64) v).readSize .q (s.regs.rsp - 16#64) =
        m.readSize .q (s.regs.rsp - 16#64) :=
    later_save_keeps m s.regs.rsp v 6 1 (by decide) (by decide) (by decide)
  rw [same6]
  have same5 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 48#64) v).readSize .q (s.regs.rsp - 16#64) =
        m.readSize .q (s.regs.rsp - 16#64) :=
    later_save_keeps m s.regs.rsp v 5 1 (by decide) (by decide) (by decide)
  rw [same5]
  have same4 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 40#64) v).readSize .q (s.regs.rsp - 16#64) =
        m.readSize .q (s.regs.rsp - 16#64) :=
    later_save_keeps m s.regs.rsp v 4 1 (by decide) (by decide) (by decide)
  rw [same4]
  have same3 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 32#64) v).readSize .q (s.regs.rsp - 16#64) =
        m.readSize .q (s.regs.rsp - 16#64) :=
    later_save_keeps m s.regs.rsp v 3 1 (by decide) (by decide) (by decide)
  rw [same3]
  have same2 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 24#64) v).readSize .q (s.regs.rsp - 16#64) =
        m.readSize .q (s.regs.rsp - 16#64) :=
    later_save_keeps m s.regs.rsp v 2 1 (by decide) (by decide) (by decide)
  rw [same2]
  rw [read_saved_word]

private theorem saved_r12 (s : Cpu) :
    (callerStackMem s).readSize .q (s.regs.rsp - 24#64) = s.regs.r12 := by
  simp only [callerStackMem, saveWords, callSaveWords, List.foldl_cons, List.foldl_nil]
  have same6 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 56#64) v).readSize .q (s.regs.rsp - 24#64) =
        m.readSize .q (s.regs.rsp - 24#64) :=
    later_save_keeps m s.regs.rsp v 6 2 (by decide) (by decide) (by decide)
  rw [same6]
  have same5 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 48#64) v).readSize .q (s.regs.rsp - 24#64) =
        m.readSize .q (s.regs.rsp - 24#64) :=
    later_save_keeps m s.regs.rsp v 5 2 (by decide) (by decide) (by decide)
  rw [same5]
  have same4 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 40#64) v).readSize .q (s.regs.rsp - 24#64) =
        m.readSize .q (s.regs.rsp - 24#64) :=
    later_save_keeps m s.regs.rsp v 4 2 (by decide) (by decide) (by decide)
  rw [same4]
  have same3 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 32#64) v).readSize .q (s.regs.rsp - 24#64) =
        m.readSize .q (s.regs.rsp - 24#64) :=
    later_save_keeps m s.regs.rsp v 3 2 (by decide) (by decide) (by decide)
  rw [same3]
  rw [read_saved_word]

private theorem saved_r13 (s : Cpu) :
    (callerStackMem s).readSize .q (s.regs.rsp - 32#64) = s.regs.r13 := by
  simp only [callerStackMem, saveWords, callSaveWords, List.foldl_cons, List.foldl_nil]
  have same6 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 56#64) v).readSize .q (s.regs.rsp - 32#64) =
        m.readSize .q (s.regs.rsp - 32#64) :=
    later_save_keeps m s.regs.rsp v 6 3 (by decide) (by decide) (by decide)
  rw [same6]
  have same5 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 48#64) v).readSize .q (s.regs.rsp - 32#64) =
        m.readSize .q (s.regs.rsp - 32#64) :=
    later_save_keeps m s.regs.rsp v 5 3 (by decide) (by decide) (by decide)
  rw [same5]
  have same4 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 40#64) v).readSize .q (s.regs.rsp - 32#64) =
        m.readSize .q (s.regs.rsp - 32#64) :=
    later_save_keeps m s.regs.rsp v 4 3 (by decide) (by decide) (by decide)
  rw [same4]
  rw [read_saved_word]

private theorem saved_r14 (s : Cpu) :
    (callerStackMem s).readSize .q (s.regs.rsp - 40#64) = s.regs.r14 := by
  simp only [callerStackMem, saveWords, callSaveWords, List.foldl_cons, List.foldl_nil]
  have same6 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 56#64) v).readSize .q (s.regs.rsp - 40#64) =
        m.readSize .q (s.regs.rsp - 40#64) :=
    later_save_keeps m s.regs.rsp v 6 4 (by decide) (by decide) (by decide)
  rw [same6]
  have same5 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 48#64) v).readSize .q (s.regs.rsp - 40#64) =
        m.readSize .q (s.regs.rsp - 40#64) :=
    later_save_keeps m s.regs.rsp v 5 4 (by decide) (by decide) (by decide)
  rw [same5]
  rw [read_saved_word]

private theorem saved_r15 (s : Cpu) :
    (callerStackMem s).readSize .q (s.regs.rsp - 48#64) = s.regs.r15 := by
  simp only [callerStackMem, saveWords, callSaveWords, List.foldl_cons, List.foldl_nil]
  have same6 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 56#64) v).readSize .q (s.regs.rsp - 48#64) =
        m.readSize .q (s.regs.rsp - 48#64) :=
    later_save_keeps m s.regs.rsp v 6 5 (by decide) (by decide) (by decide)
  rw [same6]
  rw [read_saved_word]

theorem prologue_saved_registers {s t : Cpu} (saved : PrologueState s t) : SavedCallerRegisters t.mem s := by
  rw [saved.written]
  exact ⟨saved_rbx s, saved_rbp s, saved_r12 s, saved_r13 s, saved_r14 s, saved_r15 s⟩

end Snappy.CompressBlock.X86_64
