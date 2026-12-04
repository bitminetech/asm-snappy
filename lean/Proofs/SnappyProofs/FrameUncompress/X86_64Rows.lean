import SnappyProofs.FrameUncompress.X86_64Prologue

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Site)

def located (offset : Nat) : Site := (siteAt offset).getD ⟨0, [], ⟨.ret, 1⟩⟩

def CheckedRow (offset : Nat) (instruction : Instr) : Prop :=
  siteAt offset = some (located offset) ∧ (located offset).offset = offset ∧
    (located offset).instruction = instruction ∧ (located offset).bytes.length = instruction.len

instance (offset : Nat) (instruction : Instr) : Decidable (CheckedRow offset instruction) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem singleRow {start : Invocation} {before after : Cpu} {offset : Nat} {instruction : Instr}
    (entry : Entry start) (checked : CheckedRow offset instruction) (memory : CellFrame start before.mem)
    (pc : before.rip = start.place.code + BitVec.ofNat 64 offset) (live : before.ms = none) (safe : after.ms = none)
    (effect : step instruction before = after) :
    Path start.place.code [instructionAccesses instruction instruction.len before] before after := by
  obtain ⟨found, whereAt, which, width⟩ := checked
  have known : siteAt (located offset).offset = some (located offset) := by rwa [whereAt]
  have retired := retireWrapper known (memory.wrapperImage entry) (by rwa [whereAt]) live safe (by rwa [which])
  rw [wrapperAccesses, which, width] at retired
  exact .step retired (.done _)

def direct (reg : GPR) (displacement : Val := 0) : Ea := {base := some reg, disp := displacement}

def indexed (base index : GPR) (displacement : Val := 0) : Ea :=
  {base := some base, index := some index, disp := displacement}

def move (s : Cpu) (length : Nat) (size : Size) (destination : GPR) (value : Val) : Cpu :=
  (s.setReg size destination value).setRip (s.rip + BitVec.ofNat 64 length)

def store (s : Cpu) (length : Nat) (size : Size) (destination value : Val) : Cpu :=
  { s with mem := s.mem.writeSize size destination value, rip := s.rip + BitVec.ofNat 64 length }

theorem directAddress (s : Cpu) (reg : GPR) (displacement next : Val) :
    (direct reg displacement).addr s next = s.regs.get reg + displacement := by
  simp [direct, Ea.addr, Ea.offset]

theorem indexedAddress (s : Cpu) (base index : GPR) (displacement next : Val) :
    (indexed base index displacement).addr s next = s.regs.get base + s.regs.get index + displacement := by
  simp [indexed, Ea.addr, Ea.offset, Scale.toVal]

theorem loadDirect (s : Cpu) (live : s.ms = none) (size : Size) (destination source : GPR)
    (displacement : Val) (length : Nat) :
    step ⟨.mov size (.reg destination) (.mem (direct source displacement)), length⟩ s =
      move s length size destination (s.mem.readSize size (s.regs.get source + displacement)) := by
  have unlocked : (direct source displacement).lock = false := rfl
  simp [step, Cpu.stopped, live, move, unlocked, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, directAddress]

theorem loadIndexed (s : Cpu) (live : s.ms = none) (size : Size) (destination base index : GPR)
    (displacement : Val) (length : Nat) :
    step ⟨.mov size (.reg destination) (.mem (indexed base index displacement)), length⟩ s =
      move s length size destination (s.mem.readSize size (s.regs.get base + s.regs.get index + displacement)) := by
  have unlocked : (indexed base index displacement).lock = false := rfl
  simp [step, Cpu.stopped, live, move, unlocked, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, indexedAddress]

theorem addressIndexed (s : Cpu) (live : s.ms = none) (destination base index : GPR)
    (displacement : Val) (length : Nat) :
    step ⟨.lea .q destination (indexed base index displacement), length⟩ s =
      move s length .q destination (s.regs.get base + s.regs.get index + displacement) := by
  simp [step, Cpu.stopped, live, move, indexed, Ea.offset, Scale.toVal]

theorem moveWord (s : Cpu) (live : s.ms = none) (destination source : GPR) (length : Nat) :
    step ⟨.mov .q (.reg destination) (.reg source), length⟩ s =
      move s length .q destination (s.regs.get source) := by
  simp [step, Cpu.stopped, live, move, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg]

theorem storeWord (s : Cpu) (live : s.ms = none) (destination source : GPR) (displacement : Val) (length : Nat) :
    step ⟨.mov .q (.mem (direct destination displacement)) (.reg source), length⟩ s =
      store s length .q (s.regs.get destination + displacement) (s.regs.get source) := by
  have unlocked : (direct destination displacement).lock = false := rfl
  simp [step, Cpu.stopped, live, store, unlocked, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.writeMem, directAddress, Cpu.setRip]

theorem subtractConstant (s : Cpu) (live : s.ms = none) (destination : GPR) (n : Val) (length : Nat) :
    step ⟨.bin .sub .q (.reg destination) (.imm n), length⟩ s =
      move (s.setFlags (Flags.sub .q (s.regs.get destination) n s.flags)) length .q destination
        (s.regs.get destination - n) := by
  simp [step, Cpu.stopped, live, move, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setFlags, Flags.subResult]

end Snappy.FrameUncompress.X86_64
