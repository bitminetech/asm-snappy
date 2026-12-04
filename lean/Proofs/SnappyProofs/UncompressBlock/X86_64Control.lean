import SnappyProofs.UncompressBlock.X86_64Tag
import SnappyProofs.UncompressBlock.X86_64StepMemory

namespace Snappy.UncompressBlock.X86_64

open X86

def setRax (state : Cpu) (value : Val) : Cpu :=
  { state with regs := state.regs.set .rax value }

def controlView (state : Cpu) : Cpu := eraseMemory (setRax state 0)

theorem controlView_eq {left right : Cpu} (same : controlView left = controlView right) :
    right = { setRax left right.regs.rax with mem := right.mem } := by
  have eq := congrArg (fun cpu => { setRax cpu right.regs.rax with mem := right.mem }) same
  exact eq.symm

theorem controlView_rip {left right : Cpu} (same : controlView left = controlView right) :
    left.rip = right.rip := by
  have equal := congrArg Cpu.rip same
  exact equal

theorem accesses_control (site : Site) (member : site ∈ sites) {left right : Cpu}
    (same : controlView left = controlView right) : site.accesses left = site.accesses right := by
  have normalize := controlView_eq same
  rw [site_accesses _ _ member, site_accesses _ _ member, normalize]
  cases dataSite site.offset <;> rfl

def secretOffsets : List Nat := [23, 26, 32, 136, 140, 142, 145, 148, 152, 156, 160, 162, 165, 167, 170, 173, 176, 179, 182, 184, 319, 323, 325, 328, 331, 335, 339, 343, 345, 348, 354, 357, 360, 363, 366, 369, 371, 374, 376, 379]

def payloadAt (offset : Nat) : Bool :=
  offset == 142 || offset == 167 || offset == 325 || offset == 354

def clearAt (offset : Nat) : Bool := offset == 32 || offset == 376 || offset == 379

def mayCarrySecret (offset : Nat) : Bool :=
  (secretOffsets.contains offset && !(clearAt offset)) || payloadAt offset

private def secretDecodings : List (Nat × Instr) :=
  [(23, ⟨.bin .cmp .q (.reg .rdx) (.reg .r8), 3⟩),
   (26, ⟨.jcc .ae (339), 6⟩),
   (32, ⟨.movx .zero .d .b .rax (.mem {base := some .rdx}), 3⟩),
   (136, ⟨.bin .cmp .q (.reg .rdi) (.imm 8), 4⟩),
   (140, ⟨.jcc .b (20), 2⟩),
   (142, ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩),
   (145, ⟨.mov .q (.mem {base := some .r11}) (.reg .rax), 3⟩),
   (148, ⟨.bin .add .q (.reg .rdx) (.imm 8), 4⟩),
   (152, ⟨.bin .add .q (.reg .r11) (.imm 8), 4⟩),
   (156, ⟨.bin .sub .q (.reg .rdi) (.imm 8), 4⟩),
   (160, ⟨.jmp (.rel (-26)), 2⟩),
   (162, ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩),
   (165, ⟨.jcc .e (17), 2⟩),
   (167, ⟨.movx .zero .d .b .rax (.mem {base := some .rdx}), 3⟩),
   (170, ⟨.mov .b (.mem {base := some .r11}) (.reg .rax), 3⟩),
   (173, ⟨.un .inc .q (.reg .rdx), 3⟩),
   (176, ⟨.un .inc .q (.reg .r11), 3⟩),
   (179, ⟨.un .dec .q (.reg .rdi), 3⟩),
   (182, ⟨.jmp (.rel (-22)), 2⟩),
   (184, ⟨.jmp (.rel (-166)), 5⟩),
   (319, ⟨.bin .cmp .q (.reg .rdi) (.imm 8), 4⟩),
   (323, ⟨.jcc .b (20), 2⟩),
   (325, ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩),
   (328, ⟨.mov .q (.mem {base := some .r11}) (.reg .rax), 3⟩),
   (331, ⟨.bin .add .q (.reg .rcx) (.imm 8), 4⟩),
   (335, ⟨.bin .add .q (.reg .r11) (.imm 8), 4⟩),
   (339, ⟨.bin .sub .q (.reg .rdi) (.imm 8), 4⟩),
   (343, ⟨.jmp (.rel (-26)), 2⟩),
   (345, ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩),
   (348, ⟨.jcc .e (-331), 6⟩),
   (354, ⟨.movx .zero .d .b .rax (.mem {base := some .rcx}), 3⟩),
   (357, ⟨.mov .b (.mem {base := some .r11}) (.reg .rax), 3⟩),
   (360, ⟨.un .inc .q (.reg .rcx), 3⟩),
   (363, ⟨.un .inc .q (.reg .r11), 3⟩),
   (366, ⟨.un .dec .q (.reg .rdi), 3⟩),
   (369, ⟨.jmp (.rel (-26)), 2⟩),
   (371, ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩),
   (374, ⟨.jcc .ne (3), 2⟩),
   (376, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (379, ⟨.mov .d (.reg .rax) (.imm 2), 5⟩)]

private theorem secret_decoding (site : Site) (known : site ∈ sites)
    (secret : secretOffsets.contains site.offset = true) :
    ∃ record ∈ secretDecodings, site.offset = record.1 ∧ site.instruction = record.2 := by
  have checked : sites.all (fun site =>
    !secretOffsets.contains site.offset ||
      secretDecodings.any (fun record => decide (site.offset = record.1 ∧ site.instruction = record.2))) = true := by
    decide +kernel
  have selected := List.all_eq_true.mp checked site known
  change (!secretOffsets.contains site.offset ||
    secretDecodings.any (fun record => decide (site.offset = record.1 ∧ site.instruction = record.2))) = true at selected
  rw [secret] at selected
  simpa [List.any_eq_true] using selected

private theorem payload_is_secret {offset : Nat} (payload : payloadAt offset = true) :
    secretOffsets.contains offset = true := by
  have possible : offset = 142 ∨ offset = 167 ∨ offset = 325 ∨ offset = 354 := by
    simpa [payloadAt, or_assoc] using payload
  rcases possible with rfl | rfl | rfl | rfl <;> rfl

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem secret_rax_step (site : Site) (member : site ∈ sites)
    (secret : secretOffsets.contains site.offset = true)
    (current : Cpu) (value : Val) (running : current.ms = none) :
    let left := step site.instruction current
    let right := step site.instruction (setRax current value)
    controlView left = controlView right ∧ (clearAt site.offset = true → left.regs.rax = right.regs.rax) := by
  obtain ⟨record, listed, index, instruction⟩ := secret_decoding site member secret
  rw [index, instruction]
  simp only [secretDecodings, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [step, Cpu.stopped, running, Op.lockIllegal, Op.anyLocked, Op.lockable, wellFormed2,
      Operand.isMem, setRax, Cpu.setRipChecked]
    repeat' first
    | solve | simp [setRax, controlView, eraseMemory, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
        Cpu.writeMem, Cpu.getReg, Cpu.setReg, running, Cpu.setFlags, Cpu.setRip, Cpu.halt, Cpu.undefBit,
        Regs.get, Regs.set, Ea.addr, Ea.offset, Cpu.segBase, clearAt, Flags.logic, Value.writeView, Value.trunc,
        Flags.addResult, Flags.subResult]
    | split

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 6000000 in
theorem payload_control (site : Site) (known : site ∈ sites) (payload : payloadAt site.offset = true)
    (state : Cpu) (memory : Mem) (running : state.ms = none) :
    controlView (step site.instruction state) =
      controlView (step site.instruction {state with mem := memory}) := by
  obtain ⟨record, listed, index, instruction⟩ := secret_decoding site known (payload_is_secret payload)
  rw [index] at payload
  rw [instruction]
  simp only [secretDecodings, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (simp [payloadAt] at payload)
  all_goals
    simp [setRax, controlView, eraseMemory, step, Cpu.stopped, running, Op.lockIllegal, Op.anyLocked,
      Op.lockable, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
      Cpu.setReg, Cpu.setRip, Regs.get, Regs.set]

private theorem minus_base (base offset : Val) : (base + offset - base).toNat = offset.toNat := by
  rw [BitVec.add_comm base, BitVec.add_sub_cancel]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem secret_successor (site : Site) (member : site ∈ sites) (carried : mayCarrySecret site.offset = true)
    {base : Val} {current : Cpu} (running : current.ms = none)
    (pc : current.rip = base + BitVec.ofNat 64 site.offset) :
    secretOffsets.contains (((step site.instruction current).rip - base).toNat) = true := by
  have secret : secretOffsets.contains site.offset = true := by
    rcases Bool.or_eq_true_iff.mp carried with keeps | payload
    · exact (Bool.and_eq_true_iff.mp keeps).1
    · exact payload_is_secret payload
  obtain ⟨record, listed, index, instruction⟩ := secret_decoding site member secret
  rw [index] at pc carried
  rw [instruction]
  simp only [secretDecodings, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (simp [mayCarrySecret, secretOffsets, clearAt, payloadAt] at carried)
  all_goals
    simp only [step, Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, ite_false,
      Op.lockIllegal, Op.anyLocked, Op.lockable, Op.eas, opOperands, List.any_nil, List.any_cons,
      Bool.or_false, Bool.false_or, Bool.false_and, wellFormed2, Operand.isMem, Bool.not_false, Cpu.setRip,
      Cpu.setReg, Cpu.setFlags, Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeOperand, Cpu.writeMem]
    repeat' first
    | solve | (simp only [pc, Prod.fst, BitVec.add_assoc, minus_base]; decide +kernel)
    | split
    all_goals
      simp only [pc, Prod.fst, BitVec.add_assoc, minus_base]
      decide +kernel


end Snappy.UncompressBlock.X86_64
