import SnappyProofs.CompressBlock.X86_64Prologue
import SnappyProofs.CompressBlock.X86_64BodyDriver

namespace Snappy.CompressBlock.X86_64

open X86

structure Extent where
  base : Val
  width : Nat

def Extent.contains (region : Extent) (address : Val) : Prop :=
  ContainsByte region.base region.width address

def Extent.separate (a b : Extent) : Prop :=
  ∀ p, a.contains p → ¬b.contains p

theorem Extent.separate.symm {a b : Extent} (apart : a.separate b) : b.separate a :=
  fun p bInside aInside => apart p aInside bInside

def inputExtent (s : Cpu) : Extent := ⟨sourceBase s, (sourceLength s).toNat⟩
def descriptorExtent (s : Cpu) : Extent := ⟨s.regs.rdi, 16⟩
def cursorExtent (s : Cpu) : Extent := ⟨s.regs.rdx, 8⟩
def outputExtent (s : Cpu) : Extent := ⟨outputBase s, SnappyReference.blockBound (sourceLength s).toNat⟩

def tightOutputExtent (s : Cpu) : Extent := ⟨outputBase s, tightOutput (sourceLength s).toNat⟩

private theorem tight_output_contains {s : Cpu} {loc : Val}
    (inside : (tightOutputExtent s).contains loc) : (outputExtent s).contains loc :=
  inside.widen (tightOutput_le _)

def tableExtent (s : Cpu) : Extent := ⟨s.regs.rsi, 32768⟩
def stackExtent (s : Cpu) : Extent := ⟨s.regs.rsp - 56#64, 56⟩
def returnExtent (s : Cpu) : Extent := ⟨s.regs.rsp, 8⟩
def codeExtent (base : Val) : Extent := ⟨base, 864⟩

def InitialKnown (s : Cpu) (loc : Val) : Prop :=
  (inputExtent s).contains loc ∨ (descriptorExtent s).contains loc ∨
    (cursorExtent s).contains loc ∨ (returnExtent s).contains loc

def CallReadByte (s : Cpu) (address : Val) : Prop :=
  ∃ extent ∈ [inputExtent s, descriptorExtent s, cursorExtent s,
    returnExtent s, tableExtent s, stackExtent s], extent.contains address

def CallWriteByteWithin (out : Cpu → Extent) (s : Cpu) (address : Val) : Prop :=
  ∃ extent ∈ [out s, cursorExtent s, tableExtent s, stackExtent s], extent.contains address

abbrev CallWriteByte := CallWriteByteWithin outputExtent
abbrev TightCallWriteByte := CallWriteByteWithin tightOutputExtent

theorem TightCallWriteByte.widen {s : Cpu} {loc : Val}
    (access : TightCallWriteByte s loc) : CallWriteByte s loc := by
  obtain ⟨region, member, inside⟩ := access
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨outputExtent s, by simp, tight_output_contains inside⟩
  all_goals exact ⟨_, by simp, inside⟩

structure UserRAM where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop

def InputGrantsWithin (out : Cpu → Extent) (ram : UserRAM) (base : Val) (s : Cpu) : Prop :=
  (∀ region ∈ [inputExtent s, descriptorExtent s, cursorExtent s, returnExtent s,
    tableExtent s, stackExtent s], ∀ addr, region.contains addr → ram.readable addr) ∧
  (∀ region ∈ [out s, cursorExtent s, tableExtent s, stackExtent s],
    ∀ addr, region.contains addr → ram.writable addr) ∧
  (∀ addr, (codeExtent base).contains addr → ram.executable addr)

structure CallSeparationWithin (out : Cpu → Extent) (base : Val) (s : Cpu) : Prop where
  output : ∀ region ∈ [inputExtent s, descriptorExtent s, cursorExtent s, tableExtent s,
    stackExtent s, returnExtent s, codeExtent base], (out s).separate region
  table : ∀ region ∈ [inputExtent s, descriptorExtent s, cursorExtent s,
    stackExtent s, returnExtent s, codeExtent base], (tableExtent s).separate region
  cursor : ∀ region ∈ [inputExtent s, descriptorExtent s, stackExtent s,
    returnExtent s, codeExtent base], (cursorExtent s).separate region
  stack : ∀ region ∈ [inputExtent s, descriptorExtent s, returnExtent s, codeExtent base],
    (stackExtent s).separate region

abbrev InputGrants := InputGrantsWithin outputExtent
abbrev CallSeparation := CallSeparationWithin outputExtent

def callerTarget (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

/-- Loader-established ordinary user mappings and the SysV core ABI
provide the admitted ranges, including the representable table end. -/
structure CallEntryWithin (out : Cpu → Extent) (ram : UserRAM) (base : Val) (s : Cpu) : Prop where
  atEntry : s.rip = base
  runtime : s.ms = none
  image : ImageLoaded base s.mem
  grants : InputGrantsWithin out ram base s
  separation : CallSeparationWithin out base s
  userSpace : ∀ region ∈ [inputExtent s, descriptorExtent s, cursorExtent s, out s,
    tableExtent s, stackExtent s, returnExtent s, codeExtent base], region.base.toNat + region.width ≤ 2 ^ 47
  tableEnd : s.regs.rsi.toNat + 32768 < 2 ^ 64
  bottom : 56 ≤ s.regs.rsp.toNat
  sysvAlign : s.regs.rsp.toNat % 16 = 8
  validReturn : canonical (callerTarget s) = true
  outsideReturn : ¬(codeExtent base).contains (callerTarget s)
  count : (sourceLength s).toNat ≤ 65536

abbrev CallEntry := CallEntryWithin outputExtent
abbrev TightCallEntry := CallEntryWithin tightOutputExtent

theorem CallEntry.tight {ram : UserRAM} {base : Val} {s : Cpu} (entry : CallEntry ram base s) :
    TightCallEntry ram base s := by
  refine ⟨entry.atEntry, entry.runtime, entry.image, ?_, ?_, ?_, entry.tableEnd, entry.bottom,
    entry.sysvAlign, entry.validReturn, entry.outsideReturn, entry.count⟩
  · refine ⟨entry.grants.1, ?_, entry.grants.2.2⟩
    intro region member loc inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact entry.grants.2.1 _ (by simp) loc (tight_output_contains inside)
    all_goals exact entry.grants.2.1 _ (by simp) loc inside
  · exact ⟨fun region member loc inside => entry.separation.output region member loc
      (tight_output_contains inside), entry.separation.table, entry.separation.cursor, entry.separation.stack⟩
  · intro region member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inr.inl =>
      have full := entry.userSpace (outputExtent s) (by simp)
      exact Nat.le_trans (Nat.add_le_add_left (tightOutput_le _) _) full
    all_goals exact entry.userSpace _ (by simp)

def blockPlacement (base : Val) (s : Cpu) : BlockPlacement :=
  ⟨base, sourceBase s, (sourceLength s).toNat, s.regs.rsi, outputBase s, s.regs.rsp - 56#64⟩

theorem table_address_in (s : Cpu) {index i : Nat} (mapped : index < 16384) (within : i < 2) :
    (tableExtent s).contains (tableEntry s.regs.rsi index + BitVec.ofNat 64 i) := by
  refine ⟨2 * index + i, by change 2 * index + i < 32768; omega, ?_⟩
  rw [tableEntry, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rfl

theorem TightCallEntry.geometry {ram : UserRAM} {base : Val} {s : Cpu} (entry : TightCallEntry ram base s) :
    Geometry (blockPlacement base s) := by
  refine ⟨?_, entry.count, entry.tableEnd, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have range := entry.userSpace (codeExtent base) (by simp)
    change base.toNat + 864 ≤ 2 ^ 47 at range
    have low : (base + BitVec.ofNat 64 i).toNat < 2 ^ 47 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      rw [Nat.mod_eq_of_lt (by omega : base.toNat + i < 2 ^ 64)]
      omega
    have shifted : (base + BitVec.ofNat 64 i) >>> (47 : Nat) = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt low
    change canonical (base + BitVec.ofNat 64 i) = true
    simp [canonical, shifted]
  · intro i hi j hj
    rintro ⟨byte, hbyte, equal⟩
    have code : (codeExtent base).contains (base + BitVec.ofNat 64 i) := ⟨i, hi, rfl⟩
    apply entry.separation.table (codeExtent base) (by simp) _ (table_address_in s hj hbyte)
    exact equal ▸ code
  · intro i hi j hj
    rintro ⟨byte, hbyte, equal⟩
    have source : (inputExtent s).contains (sourceBase s + BitVec.ofNat 64 i) := ⟨i, hi, rfl⟩
    apply entry.separation.table (inputExtent s) (by simp) _ (table_address_in s hj hbyte)
    exact equal ▸ source
  · intro i hi j hj eq
    have source : (inputExtent s).contains (sourceBase s + BitVec.ofNat 64 i) := ⟨i, hi, rfl⟩
    apply entry.separation.output (inputExtent s) (by simp) _ (show (tightOutputExtent s).contains _ from ⟨j, hj, rfl⟩)
    exact eq ▸ source
  · intro i hi j hj eq
    have code : (codeExtent base).contains (base + BitVec.ofNat 64 i) := ⟨i, hi, rfl⟩
    apply entry.separation.output (codeExtent base) (by simp) _ (show (tightOutputExtent s).contains _ from ⟨j, hj, rfl⟩)
    exact eq ▸ code
  · intro i hi j hj
    rintro ⟨byte, hbyte, hit⟩
    apply entry.separation.output (tableExtent s) (by simp) _ (show (tightOutputExtent s).contains _ from ⟨i, hi, rfl⟩)
    exact hit.symm ▸ table_address_in s hj hbyte

theorem CallEntry.geometry {ram : UserRAM} {base : Val} {s : Cpu} (entry : CallEntry ram base s) :
    Geometry (blockPlacement base s) :=
  entry.tight.geometry

theorem CallEntryWithin.descriptors {out : Cpu → Extent} {ram : UserRAM} {base : Val} {s : Cpu} (entry : CallEntryWithin out ram base s) :
    DescriptorSeparate s := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi given
    apply entry.separation.stack (descriptorExtent s) (by simp) _ given
    exact ⟨i, by change i < 16; omega, rfl⟩
  · intro i hi given
    apply entry.separation.stack (descriptorExtent s) (by simp) _ given
    refine ⟨8 + i, by change 8 + i < 16; omega, ?_⟩
    change _ = s.regs.rdi + BitVec.ofNat 64 (8 + i)
    rw [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]
  · intro i hi given
    apply entry.separation.cursor (stackExtent s) (by simp) _ (show (cursorExtent s).contains _ from ⟨i, hi, rfl⟩)
    exact given

theorem CallEntryWithin.stackCode {out : Cpu → Extent} {ram : UserRAM} {base : Val} {s : Cpu} (entry : CallEntryWithin out ram base s) :
    StackCodeSeparate base s.regs.rsp := by
  intro i hi depth hd j hj eq
  apply entry.separation.stack (codeExtent base) (by simp) _ (stack_slot hd hj)
  exact eq ▸ (show (codeExtent base).contains _ from ⟨i, hi, rfl⟩)

theorem CallEntry.descriptors {ram : UserRAM} {base : Val} {s : Cpu} (entry : CallEntry ram base s) :
    DescriptorSeparate s := CallEntryWithin.descriptors entry

theorem CallEntry.stackCode {ram : UserRAM} {base : Val} {s : Cpu} (entry : CallEntry ram base s) :
    StackCodeSeparate base s.regs.rsp := CallEntryWithin.stackCode entry

end Snappy.CompressBlock.X86_64
