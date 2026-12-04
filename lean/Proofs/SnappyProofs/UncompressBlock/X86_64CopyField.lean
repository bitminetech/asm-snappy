import SnappyProofs.UncompressBlock.X86_64Memory
import SnappyProofs.UncompressBlock.X86_64Tag

namespace Snappy.UncompressBlock.X86_64

open X86

inductive WideCopyField where
  | short | long
  deriving DecidableEq

def WideCopyField.size : WideCopyField → Size
  | .short => .w
  | .long => .d

def WideCopyField.checkPC : WideCopyField → Nat
  | .short => 253
  | .long => 268

def WideCopyField.loadPC : WideCopyField → Nat
  | .short => 259
  | .long => 274

def WideCopyField.compareLength (width : WideCopyField) : Instr :=
  ⟨.bin .cmp .q (.reg .rsi) (.imm (BitVec.ofNat 64 width.size.bytes)), 4⟩

def WideCopyField.refuse (width : WideCopyField) : Instr :=
  ⟨.jcc .b (BitVec.ofNat 64 (379 - width.loadPC)), 2⟩

def WideCopyField.loadOffset : WideCopyField → Instr
  | .short => ⟨.movx .zero .d .w .rsi (.mem {base := some .rdx}), 3⟩
  | .long => ⟨.mov .d (.reg .rsi) (.mem {base := some .rdx}), 2⟩

def WideCopyField.advance (width : WideCopyField) : Instr :=
  ⟨.bin .add .q (.reg .rdx) (.imm (BitVec.ofNat 64 width.size.bytes)), 4⟩

def WideCopyField.loadedPC (width : WideCopyField) : Nat := width.loadPC + width.loadOffset.len

private theorem checkedFields (width : WideCopyField) :
    AtEncoding width.checkPC width.compareLength ∧ AtEncoding (width.checkPC + 4) width.refuse ∧
      AtEncoding width.loadPC width.loadOffset ∧ AtEncoding width.loadedPC width.advance := by
  cases width <;> decide +kernel

set_option linter.unusedSimpArgs false in
private theorem compare_width (width : WideCopyField) (state : Cpu) (live : state.ms = none) :
    step width.compareLength state =
      { state with flags := Flags.sub .q state.regs.rsi (BitVec.ofNat 64 width.size.bytes) state.flags
                   rip := state.rip + 4 } := by
  simp [WideCopyField.compareLength, step, Cpu.stopped, live, Op.lockIllegal, Operand.isMem,
    wellFormed2, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Regs.get, Value.trunc_q]

private theorem compare_target (width : WideCopyField) :
    BitVec.ofNat 64 (width.checkPC + 4) + 2#64 + BitVec.ofNat 64 (379 - width.loadPC) = 379#64 := by
  cases width <;> decide

private theorem compare_fall (width : WideCopyField) :
    BitVec.ofNat 64 (width.checkPC + 4) + 2#64 = BitVec.ofNat 64 width.loadPC := by
  cases width <;> decide

private theorem field_bytes_fit (width : WideCopyField) :
    (BitVec.ofNat 64 width.size.bytes).toNat = width.size.bytes := by
  cases width <;> decide

theorem replay_wide_copy_guard {initial : CallState} {current : Cpu} (width : WideCopyField)
    (entry : CallEntry initial) (image : ImageLoaded initial.cpu.rip current.mem)
    (running : current.ms = none) (atGuard : current.rip = initial.cpu.rip + BitVec.ofNat 64 width.checkPC) :
    ∃ final trace, trace.length = 2 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final.rip = initial.cpu.rip +
        (if current.regs.rsi.toNat < width.size.bytes then 379#64 else BitVec.ofNat 64 width.loadPC) ∧
      final.regs = current.regs ∧ final.mem = current.mem ∧ final.ms = none := by
  let compared := step width.compareLength current
  have effect := compare_width width current running
  change compared = _ at effect
  have cmpPC : compared.rip = initial.cpu.rip + BitVec.ofNat 64 (width.checkPC + 4) := by
    rw [effect]
    change current.rip + 4#64 = _
    rw [atGuard, BitVec.add_assoc, ← BitVec.ofNat_add]
  have cmpMem : compared.mem = current.mem := by rw [effect]
  have cmpLive : compared.ms = none := by rw [effect]; exact running
  have cmpFlag : compared.flags.cf = decide (current.regs.rsi.toNat < width.size.bytes) := by
    rw [effect]
    change (Flags.sub .q current.regs.rsi (BitVec.ofNat 64 width.size.bytes) current.flags).cf = _
    rw [compare_q_borrow, field_bytes_fit]
  let delta := BitVec.ofNat 64 (379 - width.loadPC)
  have target : compared.rip + 2#64 + delta = initial.cpu.rip + 379#64 := by
    rw [cmpPC]
    change initial.cpu.rip + BitVec.ofNat 64 (width.checkPC + 4) + 2#64 + _ = _
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 (width.checkPC + 4))]
    exact congrArg (initial.cpu.rip + ·) (compare_target width)
  have targetValid : canonical (compared.rip + 2#64 + delta) = true := by
    rw [target]
    exact code_address entry (show 379 < 385 by decide)
  let final := step width.refuse compared
  have finalEffect := branch compared .b delta 2 cmpLive targetValid
  change final = _ at finalEffect
  have finalLive : final.ms = none := by rw [finalEffect]; exact cmpLive
  have fallPC : compared.rip + 2#64 = initial.cpu.rip + BitVec.ofNat 64 width.loadPC := by
    rw [cmpPC, BitVec.add_assoc, compare_fall]
  have finalPC : final.rip = initial.cpu.rip +
      (if current.regs.rsi.toNat < width.size.bytes then 379#64 else BitVec.ofNat 64 width.loadPC) := by
    rw [finalEffect]
    change (if Cc.b.eval compared.flags then compared.rip + 2#64 + delta else compared.rip + 2#64) = _
    by_cases tooShort : current.regs.rsi.toNat < width.size.bytes
    · simp [Cc.eval, cmpFlag, tooShort, target]
    · simp [Cc.eval, cmpFlag, tooShort, fallPC]
  obtain ⟨a, an, cmpTrace, aFree⟩ := replay_readfree (checkedFields width).1 image atGuard running cmpLive
    (by cases width <;> exact True.intro)
  obtain ⟨b, bn, branchTrace, bFree⟩ := replay_readfree (checkedFields width).2.1 (cmpMem.symm ▸ image) cmpPC cmpLive finalLive
    (by cases width <;> exact True.intro)
  exact ⟨final, a ++ b, by simp [an, bn], cmpTrace.append branchTrace,
    aFree.append bFree, finalPC, by rw [finalEffect, effect], by rw [finalEffect, effect], finalLive⟩

private theorem readN_limit (memory : Mem) (address : Val) (count : Nat) :
    (memory.readN address count).toNat < 2 ^ (8 * count) := by
  induction count generalizing address with
  | zero => exact Nat.zero_lt_one
  | succ count ih =>
    rw [Mem.readN]
    apply Nat.lt_pow_two_of_testBit
    intro bit high
    change ((memory.readN (address + 1) count <<< 8) ||| (memory.read address).setWidth 64).getLsbD bit = false
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    have left : (memory.readN (address + 1#64) count).getLsbD (bit - 8) = false := by
      change (memory.readN (address + 1) count).toNat.testBit (bit - 8) = false
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (ih _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    have right : (memory.read address).getLsbD bit = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [left, right]

set_option linter.unusedSimpArgs false in
private theorem load_wide (width : WideCopyField) (state : Cpu) (live : state.ms = none) :
    step width.loadOffset state =
      { state with regs := state.regs.set .rsi (state.mem.readSize width.size state.regs.rdx)
                   rip := state.rip + BitVec.ofNat 64 width.loadOffset.len } := by
  have fits (target : Size) (wide : 8 * width.size.bytes ≤ target.bits) :
      Value.trunc target (state.mem.readSize width.size state.regs.rdx) =
        state.mem.readSize width.size state.regs.rdx := by
    apply trunc_small
    exact Nat.lt_of_lt_of_le (readN_limit _ _ _) (Nat.pow_le_pow_right (by decide : 0 < 2) wide)
  have srcFits := fits width.size (by cases width <;> decide)
  have dstFits := fits .d (by cases width <;> decide)
  cases width <;>
    simp_all [WideCopyField.loadOffset, WideCopyField.size, step, Cpu.stopped, Op.lockIllegal,
      Operand.isMem, wellFormed2, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setRip, Cpu.setReg,
      Cpu.readMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal, Value.writeView, Value.zext, Value.trunc_q]

set_option linter.unusedSimpArgs false in
private theorem field_advance (width : WideCopyField) (state : Cpu) (live : state.ms = none) :
    step width.advance state =
      { state with regs := state.regs.set .rdx (state.regs.rdx + BitVec.ofNat 64 width.size.bytes)
                   rip := state.rip + 4
                   flags := Flags.add .q state.regs.rdx (BitVec.ofNat 64 width.size.bytes) state.flags } := by
  simp [WideCopyField.advance, step, Cpu.stopped, live, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.get,
    Flags.addResult, Value.writeView, Value.trunc_q]

theorem replay_wide_copy_field {initial : CallState} {current : Cpu} (width : WideCopyField)
    (image : ImageLoaded initial.cpu.rip current.mem) (running : current.ms = none)
    (atLoad : current.rip = initial.cpu.rip + BitVec.ofNat 64 width.loadPC)
    (readable : ∀ lane < width.size.bytes, SourceByte initial.cpu (current.regs.rdx + BitVec.ofNat 64 lane)) :
    ∃ final trace, trace.length = 2 ∧ Traced initial.cpu.rip trace current final ∧
      (∀ prior, ScopedReads initial.cpu prior trace) ∧
      metadataTrace initial.cpu trace = [(initial.cpu.mem.readN current.regs.rdx (width.size.bytes)).toNat] ∧
      final.rip = initial.cpu.rip + BitVec.ofNat 64 (width.loadedPC + 4) ∧
      final.regs = (current.regs.set .rsi (current.mem.readSize width.size current.regs.rdx)).set
        .rdx (current.regs.rdx + BitVec.ofNat 64 width.size.bytes) ∧ final.mem = current.mem ∧ final.ms = none := by
  let loaded := step width.loadOffset current
  have loadEffect := load_wide width current running
  change loaded = _ at loadEffect
  have loadPC : loaded.rip = initial.cpu.rip + BitVec.ofNat 64 width.loadedPC := by
    rw [loadEffect]
    change current.rip + BitVec.ofNat 64 width.loadOffset.len = _
    rw [atLoad, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have loadMem : loaded.mem = current.mem := by rw [loadEffect]
  have loadLive : loaded.ms = none := by rw [loadEffect]; exact running
  let final := step width.advance loaded
  have advanceEffect := field_advance width loaded loadLive
  change final = _ at advanceEffect
  have finalPC : final.rip = initial.cpu.rip + BitVec.ofNat 64 (width.loadedPC + 4) := by
    rw [advanceEffect]
    change loaded.rip + 4#64 = _
    rw [loadPC, BitVec.add_assoc, ← BitVec.ofNat_add]
  have finalLive : final.ms = none := by rw [advanceEffect]; exact loadLive
  let a := [(exactSite width.loadPC).accesses current]
  have loadTrace := replay_exact_event (checkedFields width).2.2.1 image atLoad running loadLive
  have loadScope (prior : List Val) : ScopedReads initial.cpu prior a := by
    unfold a
    rw [encoding_accesses (checkedFields width).2.2.1]
    have exactData : (dataSite width.loadPC).accesses current =
        [⟨.read, current.regs.rdx, width.size.bytes⟩] := by
      cases width <;> rfl
    rw [exactData]
    apply externalReadGroup
    rw [event_site_at (show width.loadPC < 385 by cases width <;> decide) atLoad]
    cases width <;> exact readable
  obtain ⟨b, bLen, advanceTrace, advanceFree⟩ := replay_readfree (checkedFields width).2.2.2
    (loadMem.symm ▸ image) loadPC loadLive finalLive (by cases width <;> exact True.intro)
  have exactData : dataSite width.loadPC = .metadata width.size.bytes := by
    cases width <;> rfl
  have inside : width.loadPC < 385 := by cases width <;> decide
  have data := site_metadata_only (initial := initial.cpu) (checkedFields width).2.2.1 exactData atLoad inside
  change metadataTrace initial.cpu a = _ at data
  exact ⟨final, a ++ b, by simp [a, bLen], loadTrace.append advanceTrace,
    ScopedReads.append_any loadScope advanceFree.scopedReads,
    by simp only [metadataTrace_append, List.append_nil, data, advanceFree.metadata_none], finalPC,
    by rw [advanceEffect, loadEffect]; rfl, by rw [advanceEffect]; exact loadMem, finalLive⟩


private def finishShortField : Instr := ⟨.jmp (.rel 12), 2⟩

private theorem finishShort_at : AtEncoding 266 finishShortField := by decide +kernel

set_option linter.unusedSimpArgs false in
theorem replay_short_copy_finish {initial : CallState} {current : Cpu} (entry : CallEntry initial)
    (loaded : ImageLoaded initial.cpu.rip current.mem) (running : current.ms = none)
    (pc : current.rip = initial.cpu.rip + 266#64) :
    ∃ final trace, trace.length = 1 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final = { current with rip := initial.cpu.rip + 280#64 } := by
  have targetPC : current.rip + 2#64 + 12#64 = initial.cpu.rip + 280#64 := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have target : canonical (current.rip + 2#64 + 12#64) = true := by
    rw [targetPC]
    exact code_address entry (show 280 < 385 by decide)
  have targetAt : canonical (initial.cpu.rip + 280#64) = true := targetPC ▸ target
  let final := step finishShortField current
  have effect : final = { current with rip := initial.cpu.rip + 280#64 } := by
    simp [finishShortField, final, step, Cpu.stopped, running, Op.lockIllegal, Cpu.setRipChecked,
      Cpu.setRip, targetAt, targetPC]
  have live : final.ms = none := by rw [effect]; exact running
  obtain ⟨trace, length, ran, readFree⟩ := replay_readfree finishShort_at loaded pc running live
  exact ⟨final, trace, length, ran, readFree, effect⟩


end Snappy.UncompressBlock.X86_64
