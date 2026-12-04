import SnappyProofs.UncompressBlock.X86_64PayloadGuard

namespace Snappy.UncompressBlock.X86_64

open X86

def PayloadMove.advancePC (move : PayloadMove) : Nat := move.readPC + 6

def PayloadMove.advanceSize (move : PayloadMove) : Nat := if move.size = .q then 4 else 3

def PayloadMove.stepAmount (move : PayloadMove) : Val := BitVec.ofNat 64 move.size.bytes

def PayloadMove.nextPointer (move : PayloadMove) (register : GPR) : Instr :=
  if move.size = .q then ⟨.bin .add .q (.reg register) (.imm 8), 4⟩
  else ⟨.un .inc .q (.reg register), 3⟩

def PayloadMove.reduceRemaining (move : PayloadMove) : Instr :=
  if move.size = .q then ⟨.bin .sub .q (.reg .rdi) (.imm 8), 4⟩
  else ⟨.un .dec .q (.reg .rdi), 3⟩

def PayloadMove.backPC (move : PayloadMove) : Nat := move.advancePC + 3 * move.advanceSize

def PayloadMove.backDelta (move : PayloadMove) : Val :=
  BitVec.ofNat 64 move.guardPC - BitVec.ofNat 64 (move.backPC + 2)

def PayloadMove.back (move : PayloadMove) : Instr := ⟨.jmp (.rel move.backDelta), 2⟩

private theorem advanceEncodings (move : PayloadMove) :
    AtEncoding move.advancePC (move.nextPointer move.src) ∧
      AtEncoding (move.advancePC + move.advanceSize) (move.nextPointer .r11) ∧
      AtEncoding (move.advancePC + 2 * move.advanceSize) move.reduceRemaining ∧
      AtEncoding move.backPC move.back := by
  cases move <;> decide +kernel

set_option linter.unusedSimpArgs false in
private theorem add_eight (state : Cpu) (register : GPR) (running : state.ms = none) :
    step ⟨.bin .add .q (.reg register) (.imm 8#64), 4⟩ state =
      { state with regs := state.regs.set register (state.regs.get register + 8)
                   rip := state.rip + 4
                   flags := Flags.add .q (state.regs.get register) 8 state.flags } := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.addResult, Value.writeView, Value.trunc_q]

set_option linter.unusedSimpArgs false in
private theorem advance_pointer (move : PayloadMove) (state : Cpu) (register : GPR) (running : state.ms = none) :
    let next := step (move.nextPointer register) state
    next.regs = state.regs.set register (state.regs.get register + move.stepAmount) ∧
      next.rip = state.rip + BitVec.ofNat 64 move.advanceSize ∧ next.mem = state.mem ∧ next.ms = none := by
  have byteMov := increment state register 3 running
  have wordMov := add_eight state register running
  cases move <;>
    simp [PayloadMove.nextPointer, PayloadMove.size, PayloadMove.stepAmount, PayloadMove.advanceSize,
      Size.bytes, byteMov, wordMov, running]

set_option linter.unusedSimpArgs false in
private theorem reduce_count (move : PayloadMove) (state : Cpu) (running : state.ms = none) :
    let next := step move.reduceRemaining state
    next.regs = state.regs.set .rdi (state.regs.rdi - move.stepAmount) ∧
      next.rip = state.rip + BitVec.ofNat 64 move.advanceSize ∧ next.mem = state.mem ∧ next.ms = none := by
  cases move <;>
    simp [PayloadMove.reduceRemaining, PayloadMove.size, PayloadMove.stepAmount, PayloadMove.advanceSize, Size.bytes,
      step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Flags.subResult, Value.writeView, Value.trunc_q]

set_option linter.unusedSimpArgs false in
private theorem jump_back (move : PayloadMove) (state : Cpu) (running : state.ms = none)
    (target : canonical (state.rip + 2#64 + move.backDelta) = true) :
    step move.back state = { state with rip := state.rip + 2#64 + move.backDelta } := by
  simp [PayloadMove.back, step, Cpu.stopped, running, Op.lockIllegal, Cpu.setRipChecked, target, Cpu.setRip]

def PayloadMove.nextRegs (move : PayloadMove) (state : Cpu) : Regs :=
  let source := state.regs.set move.src (state.regs.get move.src + move.stepAmount)
  let destination := source.set .r11 (state.regs.r11 + move.stepAmount)
  destination.set .rdi (state.regs.rdi - move.stepAmount)

private theorem src_noninterference (move : PayloadMove) (regs : Regs) (value : Val) :
    (regs.set move.src value).r11 = regs.r11 ∧ (regs.set move.src value).rdi = regs.rdi := by
  cases move <;> exact ⟨rfl, rfl⟩

private theorem guard_valid (move : PayloadMove) : move.guardPC < 385 := by
  cases move <;> decide

theorem replay_payload_advance {initial : CallState} {current : Cpu} (move : PayloadMove)
    (entry : CallEntry initial) (image : ImageLoaded initial.cpu.rip current.mem) (running : current.ms = none)
    (atAdvance : current.rip = initial.cpu.rip + BitVec.ofNat 64 move.advancePC) :
    ∃ final trace, trace.length = 4 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final.rip = initial.cpu.rip + BitVec.ofNat 64 move.guardPC ∧ final.regs = move.nextRegs current ∧
      final.mem = current.mem ∧ final.ms = none := by
  let source := step (move.nextPointer move.src) current
  have src := advance_pointer move current move.src running
  change source.regs = _ ∧ source.rip = _ ∧ source.mem = _ ∧ source.ms = _ at src
  have srcPC : source.rip = initial.cpu.rip + BitVec.ofNat 64 (move.advancePC + move.advanceSize) := by
    rw [src.2.1, atAdvance, BitVec.add_assoc, ← BitVec.ofNat_add]
  let destination := step (move.nextPointer .r11) source
  have dst := advance_pointer move source .r11 src.2.2.2
  change destination.regs = _ ∧ destination.rip = _ ∧ destination.mem = _ ∧ destination.ms = _ at dst
  have dstPC : destination.rip = initial.cpu.rip + BitVec.ofNat 64 (move.advancePC + 2 * move.advanceSize) := by
    rw [dst.2.1, srcPC, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have dstMem : destination.mem = current.mem := dst.2.2.1.trans src.2.2.1
  let reduced := step move.reduceRemaining destination
  have count := reduce_count move destination dst.2.2.2
  change reduced.regs = _ ∧ reduced.rip = _ ∧ reduced.mem = _ ∧ reduced.ms = _ at count
  have countPC : reduced.rip = initial.cpu.rip + BitVec.ofNat 64 move.backPC := by
    rw [count.2.1, dstPC, BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold PayloadMove.backPC
    congr 2
    omega
  have countMem : reduced.mem = current.mem := count.2.2.1.trans dstMem
  have jumpRIP : reduced.rip + 2#64 + move.backDelta =
      initial.cpu.rip + BitVec.ofNat 64 move.guardPC := by
    rw [countPC, BitVec.add_assoc (initial.cpu.rip), BitVec.add_assoc (initial.cpu.rip)]
    rw [← BitVec.ofNat_add]
    unfold PayloadMove.backDelta
    rw [BitVec.add_comm (BitVec.ofNat 64 (move.backPC + 2)), BitVec.sub_add_cancel]
  have jumpValid : canonical (reduced.rip + 2#64 + move.backDelta) = true := by
    rw [jumpRIP]
    exact code_address entry (guard_valid move)
  let final := step move.back reduced
  have effect := jump_back move reduced count.2.2.2 jumpValid
  change final = _ at effect
  have finalLive : final.ms = none := by rw [effect]; exact count.2.2.2
  have checked := advanceEncodings move
  obtain ⟨a, an, srcTrace, aFree⟩ := replay_readfree checked.1 image atAdvance running src.2.2.2
    (by cases move <;> exact True.intro)
  obtain ⟨b, bn, dstTrace, bFree⟩ := replay_readfree checked.2.1 (src.2.2.1.symm ▸ image) srcPC src.2.2.2 dst.2.2.2
    (by cases move <;> exact True.intro)
  obtain ⟨c, cn, countTrace, cFree⟩ := replay_readfree checked.2.2.1 (dstMem.symm ▸ image) dstPC dst.2.2.2 count.2.2.2
    (by cases move <;> exact True.intro)
  obtain ⟨d, dn, jumpTrace, dFree⟩ := replay_readfree checked.2.2.2 (countMem.symm ▸ image) countPC count.2.2.2 finalLive
    (by cases move <;> exact True.intro)
  refine ⟨final, a ++ b ++ c ++ d, by simp [an, bn, cn, dn],
    ((srcTrace.append dstTrace).append countTrace).append jumpTrace,
    ((aFree.append bFree).append cFree).append dFree, ?_, ?_, ?_, finalLive⟩
  · rw [effect]
    exact jumpRIP
  · rw [effect]
    change reduced.regs = _
    have sameOutput : source.regs.r11 = current.regs.r11 := by rw [src.1]; exact (src_noninterference _ _ _).1
    have sameCount : destination.regs.rdi = current.regs.rdi := by
      rw [dst.1, src.1]
      cases move <;> rfl
    rw [count.1, sameCount, dst.1]
    change ((source.regs.set .r11 (source.regs.r11 + move.stepAmount)).set .rdi _) = _
    rw [sameOutput, src.1]
    rfl
  · rw [effect]
    exact countMem


end Snappy.UncompressBlock.X86_64
