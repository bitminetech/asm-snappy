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

def CallWriteByte (s : Cpu) (address : Val) : Prop :=
  ∃ extent ∈ [outputExtent s, cursorExtent s, tableExtent s, stackExtent s], extent.contains address

structure UserRAM where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop

def InputGrants (ram : UserRAM) (base : Val) (s : Cpu) : Prop :=
  (∀ region ∈ [inputExtent s, descriptorExtent s, cursorExtent s, returnExtent s,
    tableExtent s, stackExtent s], ∀ addr, region.contains addr → ram.readable addr) ∧
  (∀ region ∈ [outputExtent s, cursorExtent s, tableExtent s, stackExtent s],
    ∀ addr, region.contains addr → ram.writable addr) ∧
  (∀ addr, (codeExtent base).contains addr → ram.executable addr)

structure CallSeparation (base : Val) (s : Cpu) : Prop where
  output : ∀ region ∈ [inputExtent s, descriptorExtent s, cursorExtent s, tableExtent s,
    stackExtent s, returnExtent s, codeExtent base], (outputExtent s).separate region
  table : ∀ region ∈ [inputExtent s, descriptorExtent s, cursorExtent s,
    stackExtent s, returnExtent s, codeExtent base], (tableExtent s).separate region
  cursor : ∀ region ∈ [inputExtent s, descriptorExtent s, stackExtent s,
    returnExtent s, codeExtent base], (cursorExtent s).separate region
  stack : ∀ region ∈ [inputExtent s, descriptorExtent s, returnExtent s, codeExtent base],
    (stackExtent s).separate region

def callerTarget (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

/-- Loader-established ordinary user mappings and the SysV core ABI
provide the admitted ranges, including the representable table end. -/
structure CallEntry (ram : UserRAM) (base : Val) (s : Cpu) : Prop where
  atEntry : s.rip = base
  runtime : s.ms = none
  image : ImageLoaded base s.mem
  grants : InputGrants ram base s
  separation : CallSeparation base s
  userSpace : ∀ region ∈ [inputExtent s, descriptorExtent s, cursorExtent s, outputExtent s,
    tableExtent s, stackExtent s, returnExtent s, codeExtent base], region.base.toNat + region.width ≤ 2 ^ 47
  tableEnd : s.regs.rsi.toNat + 32768 < 2 ^ 64
  bottom : 56 ≤ s.regs.rsp.toNat
  sysvAlign : s.regs.rsp.toNat % 16 = 8
  validReturn : canonical (callerTarget s) = true
  outsideReturn : ¬(codeExtent base).contains (callerTarget s)
  count : (sourceLength s).toNat ≤ 65536

def blockPlacement (base : Val) (s : Cpu) : BlockPlacement :=
  ⟨base, sourceBase s, (sourceLength s).toNat, s.regs.rsi, outputBase s, s.regs.rsp - 56#64⟩

theorem table_address_in (s : Cpu) {index i : Nat} (mapped : index < 16384) (within : i < 2) :
    (tableExtent s).contains (tableEntry s.regs.rsi index + BitVec.ofNat 64 i) := by
  refine ⟨2 * index + i, by change 2 * index + i < 32768; omega, ?_⟩
  rw [tableEntry, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rfl

theorem CallEntry.geometry {ram : UserRAM} {base : Val} {s : Cpu} (entry : CallEntry ram base s) :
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
    apply entry.separation.output (inputExtent s) (by simp) _ (show (outputExtent s).contains _ from ⟨j, hj, rfl⟩)
    exact eq ▸ source
  · intro i hi j hj eq
    have code : (codeExtent base).contains (base + BitVec.ofNat 64 i) := ⟨i, hi, rfl⟩
    apply entry.separation.output (codeExtent base) (by simp) _ (show (outputExtent s).contains _ from ⟨j, hj, rfl⟩)
    exact eq ▸ code
  · intro i hi j hj
    rintro ⟨byte, hbyte, hit⟩
    apply entry.separation.output (tableExtent s) (by simp) _ (show (outputExtent s).contains _ from ⟨i, hi, rfl⟩)
    exact hit.symm ▸ table_address_in s hj hbyte

theorem CallEntry.descriptors {ram : UserRAM} {base : Val} {s : Cpu} (entry : CallEntry ram base s) :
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

theorem CallEntry.stackCode {ram : UserRAM} {base : Val} {s : Cpu} (entry : CallEntry ram base s) :
    StackCodeSeparate base s.regs.rsp := by
  intro i hi depth hd j hj eq
  apply entry.separation.stack (codeExtent base) (by simp) _ (stack_slot hd hj)
  exact eq ▸ (show (codeExtent base).contains _ from ⟨i, hi, rfl⟩)

end Snappy.CompressBlock.X86_64
