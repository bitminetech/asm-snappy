import SnappyProofs.CompressBlock.X86_64WriteCoverage
import SnappyProofs.CompressBlock.X86_64DataTrace
import SnappyProofs.CompressBlock.X86_64TableSizing

namespace Snappy.CompressBlock.X86_64

open X86

def outputAddress (displacement : Val) : Operand :=
  .mem {base := some .r10, disp := displacement}

def outputStoreImm (size : Size) (displacement value : Val) (length : Nat) : Instr :=
  ⟨.mov size (outputAddress displacement) (.imm value), length⟩

def outputStoreReg (size : Size) (displacement : Val) (source : GPR) (length : Nat) : Instr :=
  ⟨.mov size (outputAddress displacement) (.reg source), length⟩

def outputStored (s : Cpu) (size : Size) (displacement value : Val) (length : Nat) : Cpu :=
  { s with
    mem := s.mem.writeSize size (s.regs.r10 + displacement) (Value.trunc size value)
    rip := s.rip + BitVec.ofNat 64 length }

set_option linter.unusedSimpArgs false in
theorem outputStoreImm_eval (s : Cpu) (size : Size) (displacement value : Val) (length : Nat)
    (live : s.ms = none) :
    step (outputStoreImm size displacement value length) s = outputStored s size displacement value length := by
  simp [outputStoreImm, outputAddress, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    Regs.get, outputStored]

set_option linter.unusedSimpArgs false in
theorem outputStoreReg_eval (s : Cpu) (size : Size) (displacement : Val) (source : GPR) (length : Nat)
    (live : s.ms = none) :
    step (outputStoreReg size displacement source length) s =
      outputStored s size displacement (s.regs.get source) length := by
  simp [outputStoreReg, outputAddress, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    Regs.get, outputStored]

inductive TagSource where
  | immediate (value : Val)
  | register (source : GPR)
  deriving DecidableEq

def TagSource.store : TagSource → Nat → Instr
  | .immediate value => outputStoreImm .b 0 value
  | .register source => outputStoreReg .b 0 source

def TagSource.value : TagSource → Regs → Val
  | .immediate value, _ => value
  | .register source, regs => regs.get source

theorem TagSource.evaluate (src : TagSource) (s : Cpu) (size : Nat) (live : s.ms = none) :
    step (src.store size) s = outputStored s .b 0 (src.value s.regs) size := by
  cases src with
  | immediate value => exact outputStoreImm_eval s .b 0 value size live
  | register source => exact outputStoreReg_eval s .b 0 source size live

theorem outputStoreImm_observed {site : Site} {s t : Cpu} {size : Size} {offset : Nat}
    {value : Val} {len : Nat} (encoded : site.instruction = outputStoreImm size (BitVec.ofNat 64 offset) value len) :
    DataTrace (fun _ => False) (ContainsByte (s.regs.r10 + BitVec.ofNat 64 offset) size.bytes)
      (site.observation s t) := by
  apply DataTrace.observation
  unfold Site.dataAccesses
  rw [encoded]
  apply DataTrace.single
  intro i hi
  simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
  change ContainsByte (s.regs.r10 + BitVec.ofNat 64 offset) size.bytes
    (s.regs.r10 + 0#64 + BitVec.ofNat 64 offset + BitVec.ofNat 64 i)
  rw [BitVec.add_zero]
  exact ⟨i, hi, rfl⟩

theorem outputStoreReg_observed {site : Site} {s t : Cpu} {size : Size} {offset : Nat}
    {source : GPR} {len : Nat} (encoded : site.instruction = outputStoreReg size (BitVec.ofNat 64 offset) source len) :
    DataTrace (fun _ => False) (ContainsByte (s.regs.r10 + BitVec.ofNat 64 offset) size.bytes)
      (site.observation s t) := by
  apply DataTrace.observation
  unfold Site.dataAccesses
  rw [encoded]
  apply DataTrace.single
  intro i hi
  simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
  change ContainsByte (s.regs.r10 + BitVec.ofNat 64 offset) size.bytes
    (s.regs.r10 + 0#64 + BitVec.ofNat 64 offset + BitVec.ofNat 64 i)
  rw [BitVec.add_zero]
  exact ⟨i, hi, rfl⟩

theorem TagSource.observed {site : Site} {s t : Cpu} {len : Nat}
    (src : TagSource) (encoded : site.instruction = src.store len) :
    DataTrace (fun _ => False) (ContainsByte s.regs.r10 1) (site.observation s t) := by
  cases src with
  | immediate value =>
    have bounds := outputStoreImm_observed (s := s) (t := t) (size := .b) (offset := 0)
      (value := value) encoded
    change DataTrace (fun _ => False) (ContainsByte (s.regs.r10 + 0#64) 1) _ at bounds
    rwa [BitVec.add_zero] at bounds
  | register source =>
    have bounds := outputStoreReg_observed (s := s) (t := t) (size := .b) (offset := 0)
      (source := source) encoded
    change DataTrace (fun _ => False) (ContainsByte (s.regs.r10 + 0#64) 1) _ at bounds
    rwa [BitVec.add_zero] at bounds

theorem outputStoreImm_covered {site : Site} {s t : Cpu} {size : Size} {offset : Nat}
    {value : Val} {len : Nat} (encoded : site.instruction = outputStoreImm size (BitVec.ofNat 64 offset) value len) :
    WrittenSpan (site.observation s t) (s.regs.r10 + BitVec.ofNat 64 offset) size.bytes := by
  have memory := write_observed (s := s) (t := t) (size := size)
    (destination := {base := some .r10, disp := BitVec.ofNat 64 offset}) (source := .imm value)
    (congrArg Instr.op encoded)
  simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte] at memory
  change WrittenSpan _ (s.regs.r10 + 0#64 + BitVec.ofNat 64 offset) _ at memory
  rwa [BitVec.add_zero] at memory

theorem outputStoreReg_covered {site : Site} {s t : Cpu} {size : Size} {offset : Nat}
    {source : GPR} {len : Nat} (encoded : site.instruction = outputStoreReg size (BitVec.ofNat 64 offset) source len) :
    WrittenSpan (site.observation s t) (s.regs.r10 + BitVec.ofNat 64 offset) size.bytes := by
  have memory := write_observed (s := s) (t := t) (size := size)
    (destination := {base := some .r10, disp := BitVec.ofNat 64 offset}) (source := .reg source)
    (congrArg Instr.op encoded)
  simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte] at memory
  change WrittenSpan _ (s.regs.r10 + 0#64 + BitVec.ofNat 64 offset) _ at memory
  rwa [BitVec.add_zero] at memory

theorem TagSource.covered {site : Site} {s t : Cpu} {len : Nat}
    (src : TagSource) (encoded : site.instruction = src.store len) :
    WrittenSpan (site.observation s t) s.regs.r10 1 := by
  cases src with
  | immediate value =>
    have memory := outputStoreImm_covered (s := s) (t := t) (size := .b) (offset := 0) (value := value) encoded
    change WrittenSpan _ (s.regs.r10 + 0#64) 1 at memory
    rwa [BitVec.add_zero] at memory
  | register source =>
    have memory := outputStoreReg_covered (s := s) (t := t) (size := .b) (offset := 0) (source := source) encoded
    change WrittenSpan _ (s.regs.r10 + 0#64) 1 at memory
    rwa [BitVec.add_zero] at memory

def advanceOutput (s : Cpu) (count : Val) : Cpu :=
  { s with
    regs := s.regs.set .r10 (s.regs.r10 + count)
    flags := Flags.add .q s.regs.r10 count s.flags
    rip := s.rip + 4#64 }

set_option linter.unusedSimpArgs false in
theorem advanceOutput_eval (s : Cpu) (count : Val) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .r10) (.imm count), 4⟩ s = advanceOutput s count := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get,
    Value.trunc_q, Value.writeView, Flags.addResult, advanceOutput]

theorem image_after_store {m : Mem} {base destination value : Val} {size : Size}
    (loaded : ImageLoaded base m)
    (disjoint : ∀ i < 864, ¬ContainsByte destination size.bytes (base + BitVec.ofNat 64 i)) :
    ImageLoaded base (m.writeSize size destination value) := by
  intro site known
  refine Eq.trans ?_ (loaded site known)
  unfold Site.bytesAt
  apply List.map_congr_left
  intro i hi
  have within := List.mem_range.mp hi
  have size := siteBound known
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact congrArg UInt8.ofBitVec (preserve_read_outside_writeN _ _ _ _ _ (disjoint _ (by omega)))

theorem byteStore_raw (m : Mem) (address data : Val) :
    m.writeSize .b address (Value.trunc .b data) = m.write address (data.setWidth 8) := by
  have same : (Value.trunc .b data).setWidth 8 = data.setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Value.trunc_getLsbD, hi, Size.bits]
  simp [Mem.writeSize, Mem.writeN, Size.bytes, same]

theorem wordStore_raw (m : Mem) (address data : Val) :
    m.writeSize .w address (Value.trunc .w data) =
      (m.write address (data.setWidth 8)).write (address + 1) ((data >>> (8 : Nat)).setWidth 8) := by
  have low : (Value.trunc .w data).setWidth 8 = data.setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have within : i < 16 := by omega
    simp [Value.trunc_getLsbD, hi, within, Size.bits]
  have high : (Value.trunc .w data >>> (8 : Nat)).setWidth 8 = (data >>> (8 : Nat)).setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have within : 8 + i < 16 := by omega
    simp [BitVec.getLsbD_ushiftRight, Value.trunc_getLsbD, hi, within, Size.bits]
  simp [Mem.writeSize, Mem.writeN, Size.bytes, low, high]

end Snappy.CompressBlock.X86_64
