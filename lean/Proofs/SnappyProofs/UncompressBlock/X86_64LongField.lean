import SnappyProofs.UncompressBlock.X86_64Bounds
import SnappyProofs.UncompressBlock.X86_64Memory

namespace Snappy.UncompressBlock.X86_64

open X86

private def zero (register : GPR) : Instr := ⟨.bin .xor .d (.reg register) (.reg register), 2⟩
private def nextByte : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .rdx}), 3⟩
private def advance : Instr := ⟨.un .inc .q (.reg .rdx), 3⟩
private def shifted : Instr := ⟨.shift .shl .q (.reg .rax) .cl, 3⟩
private def accumulate : Instr := ⟨.bin .or .q (.reg .rdi) (.reg .rax), 3⟩
private def advanceShift : Instr := ⟨.bin .add .d (.reg .rcx) (.imm 8), 3⟩
private def countdown : Instr := ⟨.un .dec .q (.reg .rsi), 3⟩
private def nextField : Instr := ⟨.jcc .ne (-20), 2⟩
private def decodedLength : Instr := ⟨.un .inc .q (.reg .rdi), 3⟩

private theorem fieldSites :
    AtEncoding 79 (zero .rdi) ∧ AtEncoding 81 (zero .rcx) ∧
    AtEncoding 83 nextByte ∧ AtEncoding 86 advance ∧ AtEncoding 89 shifted ∧
    AtEncoding 92 accumulate ∧ AtEncoding 95 advanceShift ∧ AtEncoding 98 countdown ∧
    AtEncoding 101 nextField ∧ AtEncoding 103 decodedLength := by
  decide +kernel

set_option linter.unusedSimpArgs false in
private theorem zero_reg (state : Cpu) (register : GPR) (running : state.ms = none) :
    let next := step (zero register) state
    next.regs = state.regs.set register 0 ∧ next.rip = state.rip + 2 ∧
      next.mem = state.mem ∧ next.ms = none := by
  simp [zero, step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Value.writeView, Value.trunc]

theorem replay_initialize_long_field {initial : CallState} {current : Cpu}
    (loaded : ImageLoaded initial.cpu.rip current.mem) (running : current.ms = none)
    (atField : current.rip = initial.cpu.rip + 79) :
    ∃ final trace, trace.length = 2 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final.rip = initial.cpu.rip + 83 ∧ final.regs = (current.regs.set .rdi 0).set .rcx 0 ∧
      final.mem = current.mem ∧ final.ms = none := by
  let initialized := step (zero .rdi) current
  have first := zero_reg current .rdi running
  change initialized.regs = _ ∧ initialized.rip = _ ∧ initialized.mem = _ ∧ initialized.ms = _ at first
  have firstPC : initialized.rip = initial.cpu.rip + 81 := by
    rw [first.2.1, atField, BitVec.add_assoc]
    rfl
  let final := step (zero .rcx) initialized
  have second := zero_reg initialized .rcx first.2.2.2
  change final.regs = _ ∧ final.rip = _ ∧ final.mem = _ ∧ final.ms = _ at second
  have finalPC : final.rip = initial.cpu.rip + 83 := by
    rw [second.2.1, firstPC, BitVec.add_assoc]
    rfl
  obtain ⟨a, aLen, clearedValue, aFree⟩ := replay_readfree fieldSites.1 loaded atField running first.2.2.2
  obtain ⟨b, bLen, clearedShift, bFree⟩ := replay_readfree fieldSites.2.1 (first.2.2.1.symm ▸ loaded)
    firstPC first.2.2.2 second.2.2.2
  exact ⟨final, a ++ b, by simp [aLen, bLen], clearedValue.append clearedShift, aFree.append bFree,
    finalPC, by rw [second.1, first.1], second.2.2.1.trans first.2.2.1, second.2.2.2⟩

set_option linter.unusedSimpArgs false in
private theorem shift_byte (state : Cpu) (count : Nat) (small : count < 64)
    (live : state.ms = none) (countReg : state.regs.rcx = BitVec.ofNat 64 count) :
    let next := step shifted state
    next.regs = state.regs.set .rax (state.regs.rax <<< count) ∧ next.rip = state.rip + 3 ∧
      next.mem = state.mem ∧ next.ms = none := by
  have fits (size : Size) (bounded : count < 2 ^ size.bits) : Value.trunc size (BitVec.ofNat 64 count) =
      BitVec.ofNat 64 count := by
    apply trunc_small
    simp only [BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) bounded
  have countValue : Flags.shiftCount .q ((Value.trunc .b state.regs.rcx).setWidth 8) = count := by
    rw [countReg, fits .b (by simp only [Size.bits]; omega)]
    simp [Flags.shiftCount, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega : count < 256),
      Nat.mod_eq_of_lt (by omega : count < 2 ^ 64)]
  by_cases countZero : count = 0 <;>
    simp [shifted, step, Cpu.stopped, live, Op.lockIllegal, Operand.isMem, Cpu.readOperand, Cpu.getReg,
      Regs.get, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.writeOperand, Cpu.undefBit, Value.trunc_q,
      countValue, countZero]

set_option linter.unusedSimpArgs false in
private theorem or_byte (state : Cpu) (live : state.ms = none) :
    let next := step accumulate state
    next.regs = state.regs.set .rdi (state.regs.rdi ||| state.regs.rax) ∧ next.rip = state.rip + 3 ∧
      next.mem = state.mem ∧ next.ms = none := by
  simp [accumulate, step, Cpu.stopped, live, Op.lockIllegal, Operand.isMem, wellFormed2, Cpu.readOperand,
    Cpu.getReg, Regs.get, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.writeOperand, Cpu.undefBit, Value.trunc_q]

set_option linter.unusedSimpArgs false in
private theorem advance_shift_count (state : Cpu) (count : Nat) (bounded : count < 32)
    (live : state.ms = none) (countReg : state.regs.rcx = BitVec.ofNat 64 count) :
    let next := step advanceShift state
    next.regs = state.regs.set .rcx (BitVec.ofNat 64 (count + 8)) ∧ next.rip = state.rip + 3 ∧
      next.mem = state.mem ∧ next.ms = none := by
  have fits {value : Nat} (less : value < 40) :
      Value.trunc .d (BitVec.ofNat 64 value) = BitVec.ofNat 64 value := by
    apply trunc_small
    simp only [BitVec.toNat_ofNat, Size.bits]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have addEight : BitVec.ofNat 64 count + 8#64 = BitVec.ofNat 64 (count + 8) := by
    rw [BitVec.ofNat_add]
  simp [advanceShift, step, Cpu.stopped, live, Op.lockIllegal, Operand.isMem, wellFormed2, Cpu.readOperand,
    Cpu.getReg, Regs.get, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.writeOperand, Value.writeView, Flags.addResult,
    countReg, fits (by omega : count < 40), show Value.trunc .d 8#64 = 8#64 from rfl, addEight,
    fits (by omega : count + 8 < 40)]

set_option linter.unusedSimpArgs false in
private theorem decrement_width (state : Cpu) (live : state.ms = none) :
    let next := step countdown state
    next.regs = state.regs.set .rsi (state.regs.rsi - 1) ∧ next.rip = state.rip + 3 ∧
      next.flags.zf = decide (state.regs.rsi = 1) ∧ next.mem = state.mem ∧ next.ms = none := by
  simp [countdown, step, Cpu.stopped, live, Op.lockIllegal, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Regs.get, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.writeOperand, Value.trunc_q, Flags.dec, Flags.subResult]
  simpa only [Flags.sub, Flags.subResult, Value.trunc_q] using compare_zero state.regs.rsi 1#64 state.flags


def fieldByte (current : Cpu) : Val := (current.mem.read current.regs.rdx).zeroExtend 64

def afterFieldByte (current : Cpu) (count : Nat) : Regs :=
  { current.regs with
    rax := fieldByte current <<< count
    rdx := current.regs.rdx + 1
    rdi := current.regs.rdi ||| (fieldByte current <<< count)
    rcx := BitVec.ofNat 64 (count + 8)
    rsi := current.regs.rsi - 1 }

set_option linter.unusedSimpArgs false in
/-- A single little-endian length byte. A checked caller of this lemma
supplies the field-fit guard and uses the post-state for the next byte. -/
theorem replay_long_field_byte {initial : CallState} {current : Cpu} {count : Nat}
    (entry : CallEntry initial) (image : ImageLoaded initial.cpu.rip current.mem)
    (atByte : current.rip = initial.cpu.rip + 83)
    (live : current.ms = none) (countSmall : count < 32)
    (shiftCount : current.regs.rcx = BitVec.ofNat 64 count)
    (readable : SourceByte initial.cpu current.regs.rdx) :
    ∃ final trace, trace.length = 7 ∧ Traced initial.cpu.rip trace current final ∧
      (∀ prior, ScopedReads initial.cpu prior trace) ∧
      metadataTrace initial.cpu trace = [(initial.cpu.mem.readN current.regs.rdx (1)).toNat] ∧
      final.rip = initial.cpu.rip + (if current.regs.rsi = 1#64 then 103#64 else 83#64) ∧
      final.regs = afterFieldByte current count ∧
      final.mem = current.mem ∧ final.ms = none := by
  let read := step nextByte current
  have readEffect : read =
      { current with regs := current.regs.set .rax (fieldByte current)
                     rip := initial.cpu.rip + 86 } := by
    change step ⟨.movx .zero .d .b .rax (.mem {base := some .rdx}), 3⟩ current = _
    rw [load_byte current .rax .rdx 3 live, atByte, BitVec.add_assoc]
    rfl
  have readLive : read.ms = none := by rw [readEffect]; exact live
  have readMem : read.mem = current.mem := by rw [readEffect]
  have readPC : read.rip = initial.cpu.rip + 86 := by rw [readEffect]
  let advanced := step advance read
  have advanceEffect : advanced =
      { read with regs := read.regs.set .rdx (current.regs.rdx + 1)
                  flags := Flags.inc .q current.regs.rdx read.flags
                  rip := initial.cpu.rip + 89 } := by
    change step ⟨.un .inc .q (.reg .rdx), 3⟩ read = _
    rw [increment read .rdx 3 readLive, readEffect, BitVec.add_assoc]
    rfl
  have advanceLive : advanced.ms = none := by rw [advanceEffect]; exact readLive
  have advanceMem : advanced.mem = current.mem := by rw [advanceEffect]; exact readMem
  have advancePC : advanced.rip = initial.cpu.rip + 89 := by rw [advanceEffect]
  have shiftReg : advanced.regs.rcx = BitVec.ofNat 64 count := by
    rw [advanceEffect, readEffect]
    exact shiftCount
  let shiftedByte := step shifted advanced
  have shiftedView := shift_byte advanced count (by omega) advanceLive shiftReg
  change shiftedByte.regs = _ ∧ shiftedByte.rip = _ ∧ shiftedByte.mem = _ ∧ shiftedByte.ms = _ at shiftedView
  have shiftPC : shiftedByte.rip = initial.cpu.rip + 92 := by
    rw [shiftedView.2.1, advancePC, BitVec.add_assoc]
    rfl
  have shiftMem : shiftedByte.mem = current.mem := shiftedView.2.2.1.trans advanceMem
  let collected := step accumulate shiftedByte
  have orView := or_byte shiftedByte shiftedView.2.2.2
  change collected.regs = _ ∧ collected.rip = _ ∧ collected.mem = _ ∧ collected.ms = _ at orView
  have orPC : collected.rip = initial.cpu.rip + 95 := by
    rw [orView.2.1, shiftPC, BitVec.add_assoc]
    rfl
  have orMem : collected.mem = current.mem := orView.2.2.1.trans shiftMem
  have nextCount : collected.regs.rcx = BitVec.ofNat 64 count := by
    rw [orView.1, shiftedView.1]
    exact shiftReg
  let increased := step advanceShift collected
  have addView := advance_shift_count collected count countSmall orView.2.2.2 nextCount
  change increased.regs = _ ∧ increased.rip = _ ∧ increased.mem = _ ∧ increased.ms = _ at addView
  have addPC : increased.rip = initial.cpu.rip + 98 := by
    rw [addView.2.1, orPC, BitVec.add_assoc]
    rfl
  have addMem : increased.mem = current.mem := addView.2.2.1.trans orMem
  let decreased := step countdown increased
  have decView := decrement_width increased addView.2.2.2
  change decreased.regs = _ ∧ decreased.rip = _ ∧ decreased.flags.zf = _ ∧ decreased.mem = _ ∧
    decreased.ms = _ at decView
  have decPC : decreased.rip = initial.cpu.rip + 101 := by
    rw [decView.2.1, addPC, BitVec.add_assoc]
    rfl
  have decMem : decreased.mem = current.mem := decView.2.2.2.1.trans addMem
  have fieldWidth : increased.regs.rsi = current.regs.rsi := by
    rw [addView.1, orView.1, shiftedView.1, advanceEffect, readEffect]
    rfl
  have targetPC : decreased.rip + 2#64 + (-20 : Val) = initial.cpu.rip + 83#64 := by
    rw [decPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have targetCanonical : canonical (decreased.rip + 2#64 + (-20 : Val)) = true := by
    rw [targetPC]
    exact code_address entry (show 83 < 385 by decide)
  let final := step nextField decreased
  have finalEffect := branch decreased .ne (-20) 2 decView.2.2.2.2 targetCanonical
  change final = _ at finalEffect
  have finalPC : final.rip = initial.cpu.rip + (if current.regs.rsi = 1#64 then 103#64 else 83#64) := by
    rw [finalEffect]
    by_cases done : current.regs.rsi = 1#64 <;>
      simp [Cc.eval, decView.2.2.1, fieldWidth, done, decPC, targetPC, BitVec.add_assoc]
  have finalLive : final.ms = none := by rw [finalEffect]; exact decView.2.2.2.2
  let a := [(exactSite 83).accesses current]
  have readTrace := replay_exact_event fieldSites.2.2.1 image atByte live readLive
  have aScope : ∀ prior, ScopedReads initial.cpu prior a := by
    intro prior
    unfold a
    rw [encoding_accesses fieldSites.2.2.1]
    change ScopedReads initial.cpu prior [[⟨.fetch, current.rip, (exactSite 83).bytes.length⟩,
      ⟨.read, current.regs.rdx, 1⟩]]
    apply externalReadGroup
    rw [event_site_at (show 83 < 385 by decide) atByte]
    intro lane fits
    obtain rfl : lane = 0 := by omega
    rw [BitVec.add_zero]
    exact readable
  obtain ⟨b, bn, nextTrace, bFree⟩ := replay_readfree fieldSites.2.2.2.1 (readMem.symm ▸ image) readPC readLive advanceLive
  obtain ⟨c, cn, shiftTrace, cFree⟩ := replay_readfree fieldSites.2.2.2.2.1 (advanceMem.symm ▸ image) advancePC
    advanceLive shiftedView.2.2.2
  obtain ⟨d, dn, orTrace, dFree⟩ := replay_readfree fieldSites.2.2.2.2.2.1 (shiftMem.symm ▸ image) shiftPC
    shiftedView.2.2.2 orView.2.2.2
  obtain ⟨e, en, addTrace, eFree⟩ := replay_readfree fieldSites.2.2.2.2.2.2.1 (orMem.symm ▸ image) orPC
    orView.2.2.2 addView.2.2.2
  obtain ⟨f, fn, decTrace, fFree⟩ := replay_readfree fieldSites.2.2.2.2.2.2.2.1 (addMem.symm ▸ image) addPC
    addView.2.2.2 decView.2.2.2.2
  obtain ⟨g, gn, branchTrace, gFree⟩ := replay_readfree fieldSites.2.2.2.2.2.2.2.2.1 (decMem.symm ▸ image) decPC
    decView.2.2.2.2 finalLive
  refine ⟨final, a ++ b ++ c ++ d ++ e ++ f ++ g, by simp [a, bn, cn, dn, en, fn, gn],
    (((((readTrace.append nextTrace).append shiftTrace).append orTrace).append addTrace).append decTrace).append
      branchTrace, ?_, ?_, finalPC, ?_, by rw [finalEffect]; exact decMem, finalLive⟩
  · have ta := ScopedReads.append_any aScope bFree.scopedReads
    have tb := ScopedReads.append_any ta cFree.scopedReads
    have tc := ScopedReads.append_any tb dFree.scopedReads
    have td := ScopedReads.append_any tc eFree.scopedReads
    have te := ScopedReads.append_any td fFree.scopedReads
    exact ScopedReads.append_any te gFree.scopedReads
  · have data := site_metadata_only (initial := initial.cpu) fieldSites.2.2.1
      (show dataSite 83 = .metadata 1 by decide) atByte (by decide)
    change metadataTrace initial.cpu a = _ at data
    simp only [metadataTrace_append, List.nil_append, List.append_nil, data, bFree.metadata_none, cFree.metadata_none, dFree.metadata_none,
      eFree.metadata_none, fFree.metadata_none, gFree.metadata_none]
  · rw [finalEffect]
    change decreased.regs = _
    rw [decView.1, fieldWidth, addView.1, orView.1, shiftedView.1, advanceEffect, readEffect]
    rfl


theorem replay_decoded_length {initial : CallState} {current : Cpu}
    (loaded : ImageLoaded initial.cpu.rip current.mem) (running : current.ms = none)
    (atLength : current.rip = initial.cpu.rip + 103#64) :
    ∃ final trace, trace.length = 1 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final.rip = initial.cpu.rip + 106#64 ∧ final.regs = current.regs.set .rdi (current.regs.rdi + 1) ∧
      final.mem = current.mem ∧ final.ms = none := by
  let final := step decodedLength current
  have effect := increment current .rdi 3 running
  change final = _ at effect
  have pc : final.rip = initial.cpu.rip + 106#64 := by
    rw [effect]
    change current.rip + 3#64 = _
    rw [atLength, BitVec.add_assoc]
    rfl
  have live : final.ms = none := by rw [effect]; exact running
  obtain ⟨trace, n, replay, free⟩ := replay_readfree fieldSites.2.2.2.2.2.2.2.2.2 loaded atLength running live
  exact ⟨final, trace, n, replay, free, pc, by rw [effect]; rfl, by rw [effect], live⟩


end Snappy.UncompressBlock.X86_64
