import SnappyProofs.CompressBlock.X86_64DataTrace
import SnappyProofs.CompressBlock.X86_64TableSizing

namespace Snappy.CompressBlock.X86_64

open X86

def slotAddress (s : Cpu) (index : GPR) : Val :=
  s.regs.rsi + s.regs.get index * 2

def readSlotInstr (index : GPR) (length : Nat) : Instr :=
  ⟨.movx .zero .d .w .rdi (.mem {base := some .rsi, index := some index, scale := .s2}), length⟩

def writeSlotInstr (index source : GPR) (length : Nat) : Instr :=
  ⟨.mov .w (.mem {base := some .rsi, index := some index, scale := .s2}) (.reg source), length⟩

def afterReadSlot (s : Cpu) (index : GPR) (length : Nat) : Cpu :=
  { s with
    regs := s.regs.set .rdi (Value.writeView .d s.regs.rdi
      (Value.zext .w (s.mem.readSize .w (slotAddress s index))))
    rip := s.rip + BitVec.ofNat 64 length }

def afterWriteSlot (s : Cpu) (index source : GPR) (length : Nat) : Cpu :=
  { s with
    mem := s.mem.writeSize .w (slotAddress s index) (Value.trunc .w (s.regs.get source))
    rip := s.rip + BitVec.ofNat 64 length }

set_option linter.unusedSimpArgs false in
theorem readSlot_eval (s : Cpu) (index : GPR) (length : Nat) (live : s.ms = none) :
    step (readSlotInstr index length) s = afterReadSlot s index length := by
  simp [readSlotInstr, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, afterReadSlot, slotAddress, Regs.get, Scale.toVal]

set_option linter.unusedSimpArgs false in
theorem writeSlot_eval (s : Cpu) (index source : GPR) (length : Nat) (live : s.ms = none) :
    step (writeSlotInstr index source length) s = afterWriteSlot s index source length := by
  simp [writeSlotInstr, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    afterWriteSlot, slotAddress, Regs.get, Scale.toVal]

theorem readSlot_observed {site : Site} {s t : Cpu} {index : GPR} {n : Nat}
    (encoded : site.instruction = readSlotInstr index n) :
    DataTrace (ContainsByte (slotAddress s index) 2) (fun _ => False) (site.observation s t) := by
  apply DataTrace.observation
  unfold Site.dataAccesses
  rw [encoded]
  apply DataTrace.single
  intro i hi
  simp only [Ea.addr, Ea.offset, Regs.get, Scale.toVal, Bool.false_eq_true, ↓reduceIte]
  change ContainsByte (slotAddress s index) 2 (slotAddress s index + 0#64 + BitVec.ofNat 64 i)
  rw [BitVec.add_zero]
  exact ⟨i, hi, rfl⟩

theorem writeSlot_observed {site : Site} {s t : Cpu} {index source : GPR} {n : Nat}
    (encoded : site.instruction = writeSlotInstr index source n) :
    DataTrace (fun _ => False) (ContainsByte (slotAddress s index) 2) (site.observation s t) := by
  apply DataTrace.observation
  unfold Site.dataAccesses
  rw [encoded]
  apply DataTrace.single
  intro i hi
  simp only [Ea.addr, Ea.offset, Regs.get, Scale.toVal, Bool.false_eq_true, ↓reduceIte]
  change ContainsByte (slotAddress s index) 2 (slotAddress s index + 0#64 + BitVec.ofNat 64 i)
  rw [BitVec.add_zero]
  exact ⟨i, hi, rfl⟩

theorem image_after_slot {m : Mem} {base destination value : Val}
    (loaded : ImageLoaded base m)
    (disjoint : ∀ i < 864, ¬ContainsByte destination 2 (base + BitVec.ofNat 64 i)) :
    ImageLoaded base (m.writeSize .w destination value) := by
  intro site known
  refine Eq.trans ?_ (loaded site known)
  unfold Site.bytesAt
  apply List.map_congr_left
  intro i hi
  have within := List.mem_range.mp hi
  have size := siteBound known
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact congrArg UInt8.ofBitVec (preserve_read_outside_writeN _ _ _ _ _ (disjoint _ (by omega)))

/-- The probe uses the old predecessor in RDI and replaces only the
selected sixteen-bit table slot with the current source position. -/
theorem probe_replace_slot_observed {s : Cpu} {base : Val}
    (loaded : ImageLoaded base s.mem) (pc : s.rip = base + 155#64) (live : s.ms = none) :
    let t := afterWriteSlot (afterReadSlot s .r15 5) .r15 .r14 5
    ∃ events, Prefix base s t 2 events ∧ t.rip = base + 165#64 ∧ t.ms = none ∧
      t.mem = s.mem.writeSize .w (slotAddress s .r15) (Value.trunc .w s.regs.r14) ∧
      t.regs.rdi = Value.writeView .d s.regs.rdi (Value.zext .w (s.mem.readSize .w (slotAddress s .r15))) ∧
      DataTrace (ContainsByte (slotAddress s .r15) 2) (ContainsByte (slotAddress s .r15) 2) events := by
  let readSite : Site := ⟨155, [0x42, 0x0f, 0xb7, 0x3c, 0x7e], readSlotInstr .r15 5⟩
  let writeSite : Site := ⟨160, [0x66, 0x46, 0x89, 0x34, 0x7e], writeSlotInstr .r15 .r14 5⟩
  let a := afterReadSlot s .r15 5
  let b := afterWriteSlot a .r15 .r14 5
  have i0 : siteAt readSite.offset = some readSite := by decide +kernel
  have i1 : siteAt writeSite.offset = some writeSite := by decide +kernel
  have aPC : a.rip = base + 160#64 := by
    change s.rip + 5#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have bPC : b.rip = base + 165#64 := by
    change a.rip + 5#64 = _
    rw [aPC, BitVec.add_assoc]
    rfl
  have first := prefix_endpoint (s := s) (m := a) (site := readSite) i0 loaded pc
    (by decide) live live (readSlot_eval s .r15 5 live) (by intro bad; cases bad)
  have second := prefix_endpoint (s := a) (m := b) (site := writeSite) i1 loaded aPC
    (by decide) live live (writeSlot_eval a .r15 .r14 5 live) (by intro bad; cases bad)
  refine ⟨_, first.append second, bPC, live, rfl, rfl, ?_⟩
  apply DataTrace.append
  · apply DataTrace.observation
    apply DataTrace.single
    intro i hi
    simp only [Ea.addr, Ea.offset, Regs.get, Scale.toVal, Bool.false_eq_true, ↓reduceIte]
    change ContainsByte (slotAddress s .r15) 2 (slotAddress s .r15 + 0#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_zero]
    exact ⟨i, hi, rfl⟩
  · apply DataTrace.observation
    apply DataTrace.single
    intro i hi
    simp only [Ea.addr, Ea.offset, Regs.get, Scale.toVal, Bool.false_eq_true, ↓reduceIte]
    change ContainsByte (slotAddress s .r15) 2 (slotAddress s .r15 + 0#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_zero]
    exact ⟨i, hi, rfl⟩

/-- The probe uses the old predecessor in RDI and replaces only the
selected sixteen-bit table slot with the current source position. -/
theorem probe_replace_slot {s : Cpu} {base : Val}
    (loaded : ImageLoaded base s.mem) (pc : s.rip = base + 155#64) (live : s.ms = none) :
    let t := afterWriteSlot (afterReadSlot s .r15 5) .r15 .r14 5
    ∃ events, Prefix base s t 2 events ∧ t.rip = base + 165#64 ∧ t.ms = none ∧
      t.mem = s.mem.writeSize .w (slotAddress s .r15) (Value.trunc .w s.regs.r14) ∧
      t.regs.rdi = Value.writeView .d s.regs.rdi (Value.zext .w (s.mem.readSize .w (slotAddress s .r15))) := by
  obtain ⟨events, ran, endPC, alive, memory, prior, _⟩ := probe_replace_slot_observed loaded pc live
  exact ⟨events, ran, endPC, alive, memory, prior⟩

end Snappy.CompressBlock.X86_64
