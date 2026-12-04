import SnappyProofs.CompressBlock.X86_64ProbeBody
import SnappyProofs.CompressBlock.X86_64ZeroSlots
import SnappyProofs.CompressBlock.X86_64TagStores

namespace Snappy.CompressBlock.X86_64

open X86

def tableEntry (base : Val) (index : Nat) : Val :=
  base + BitVec.ofNat 64 (2 * index)

def tableRead (memory : Mem) (base : Val) (index : Nat) : Val :=
  memory.readSize .w (tableEntry base index)

def PriorTable (memory : Mem) (base : Val) (slots current : Nat) : Prop :=
  ∀ i < slots, (tableRead memory base i).toNat < current

theorem addressed_entry (s : Cpu) (index : GPR) :
    slotAddress s index = tableEntry s.regs.rsi (s.regs.get index).toNat := by
  unfold slotAddress tableEntry
  apply congrArg (s.regs.rsi + ·)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  change (s.regs.get index).toNat * 2 % 2 ^ 64 = (2 * (s.regs.get index).toNat) % 2 ^ 64
  rw [Nat.mul_comm]

private theorem table_read_keeps (m : Mem) (base : Val) {i j : Nat}
    (iFit : i < 16384) (jFit : j < 16384) (different : i ≠ j) (value : Val) :
    tableRead (m.writeSize .w (tableEntry base j) value) base i = tableRead m base i := by
  apply Mem.readN_congr
  intro offset within
  apply preserve_read_outside_writeN
  rintro ⟨digit, fits, hit⟩
  unfold tableEntry at hit
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat] at hit
  have width : offset < 2 := within
  have count : digit < 2 := fits
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp hit)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * i + offset < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * j + digit < 2 ^ 64)] at same
  omega

set_option linter.unusedSimpArgs false in
theorem table_read_write (m : Mem) (slot value : Val) :
    (m.writeSize .w slot (Value.trunc .w value)).readSize .w slot = Value.trunc .w value := by
  rw [wordStore_raw]
  have other : slot ≠ slot + 1 := by bv_omega
  change (((m.write slot (value.setWidth 8)).write (slot + 1) ((value >>> (8 : Nat)).setWidth 8)).readN slot 2) = _
  simp only [Mem.readN, Mem.read_write_same, Mem.read_write_ne _ _ _ _ other, BitVec.zero_shiftLeft,
    BitVec.zero_or]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Value.trunc_getLsbD]
  by_cases low : i < 8
  · simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, low, hi,
      Value.trunc_getLsbD, Size.bits, show i < 16 by omega]
  · by_cases inside : i < 16
    · have shifted : i - 8 < 8 := by omega
      have index : 8 + (i - 8) = i := by omega
      simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_setWidth, low, hi, shifted, inside, Value.trunc_getLsbD, Size.bits, index]
    · have high : ¬i - 8 < 8 := by omega
      simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        low, hi, high, inside, Value.trunc_getLsbD, Size.bits]

theorem slot_stored_position (s : Cpu) (bound : s.regs.r14.toNat < 65536) :
    Value.trunc .w s.regs.r14 = s.regs.r14 := by
  apply BitVec.eq_of_toNat_eq
  rw [truncateNat]
  exact Nat.mod_eq_of_lt bound

theorem probePredecessor_value (s : Cpu) :
    probePredecessor s = tableRead s.mem s.regs.rsi s.regs.r15.toNat := by
  rw [probePredecessor, addressed_entry s .r15]
  change Value.trunc .d (Value.trunc .w (tableRead s.mem s.regs.rsi s.regs.r15.toNat)) = _
  have fits : (tableRead s.mem s.regs.rsi s.regs.r15.toNat).toNat < 2 ^ Size.w.bits :=
    readN_fits s.mem (tableEntry s.regs.rsi s.regs.r15.toNat) 2
  apply BitVec.eq_of_toNat_eq
  rw [truncateNat, truncateNat, Nat.mod_eq_of_lt fits]
  exact Nat.mod_eq_of_lt (by change _ < 2 ^ 16 at fits; change _ < 2 ^ 32; omega)

theorem table_update_prior {m : Mem} {base value : Val} {slots next index : Nat}
    (tab : PriorTable m base slots next) (cap : slots ≤ 16384)
    (mapped : index < slots) (valueFit : value.toNat < 65536) (prior : value.toNat < next) :
    PriorTable (m.writeSize .w (tableEntry base index) (Value.trunc .w value)) base slots next := by
  intro i within
  by_cases same : i = index
  · subst i
    unfold tableRead
    rw [table_read_write, truncateNat]
    change value.toNat % 65536 < next
    rwa [Nat.mod_eq_of_lt valueFit]
  · rw [table_read_keeps _ _ (by omega) (by omega) same]
    exact tab i within

theorem table_initialized (m : Mem) (base : Val) (rows : Nat) (fit : 8 * rows ≤ 2 ^ 64)
    (position : Nat) (positive : 0 < position) :
    PriorTable (zeroWords m base rows) base (4 * rows) position := by
  intro i within
  unfold tableRead tableEntry
  rw [zeroWords_slot m base rows fit i within]
  exact positive

end Snappy.CompressBlock.X86_64
