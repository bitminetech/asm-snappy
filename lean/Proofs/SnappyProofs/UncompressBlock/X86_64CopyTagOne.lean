import SnappyProofs.UncompressBlock.X86_64CopyDispatch
import SnappyProofs.UncompressBlock.X86_64Segment

namespace Snappy.UncompressBlock.X86_64

open X86

private def cursorCheck : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r8), 3⟩
private def rejectField : Instr := ⟨.jcc .ae 171, 6⟩

private theorem tagOneGuard : AtEncoding 199 cursorCheck ∧ AtEncoding 202 rejectField := by
  decide +kernel

theorem replay_copy_one_guard {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (position : Position initial.cpu current consumed produced)
    (pc : current.rip = initial.cpu.rip + 199#64) :
    ∃ final trace, trace.length = 2 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final.rip = initial.cpu.rip + (if consumed < sourceSize initial.cpu then 208#64 else 379#64) ∧
      final.regs = current.regs ∧ final.mem = current.mem ∧ final.ms = none := by
  let compared := step cursorCheck current
  have cmp : compared = { current with flags := Flags.sub .q current.regs.rdx current.regs.r8 current.flags
                                       rip := current.rip + 3 } :=
    compare_q current .rdx .r8 3 position.running
  have cmpPC : compared.rip = initial.cpu.rip + 202#64 := by
    rw [cmp]
    change current.rip + 3#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have cmpMem : compared.mem = current.mem := by rw [cmp]
  have cmpLive : compared.ms = none := by rw [cmp]; exact position.running
  have cmpFlag : compared.flags.cf = decide (consumed < sourceSize initial.cpu) := by
    rw [cmp]
    change (Flags.sub .q current.regs.rdx current.regs.r8 current.flags).cf = _
    rw [compare_q_borrow, position.sourceCursor, position.sourceEnd]
    have inside := position.sourceWithin
    rw [address_nat _ _ (by have := entry.sourceEnd; omega), address_nat _ _ entry.sourceEnd]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  have target : canonical (compared.rip + 6#64 + 171#64) = true := by
    rw [cmpPC, BitVec.add_assoc, BitVec.add_assoc]
    exact code_address entry (show 379 < 385 by decide)
  let final := step rejectField compared
  have effect := branch compared .ae 171 6 cmpLive target
  change final = _ at effect
  have live : final.ms = none := by rw [effect]; exact cmpLive
  have finalPC : final.rip = initial.cpu.rip + (if consumed < sourceSize initial.cpu then 208#64 else 379#64) := by
    rw [effect]
    by_cases readable : consumed < sourceSize initial.cpu <;>
      simp [Cc.eval, cmpFlag, cmpPC, readable, BitVec.add_assoc]
  obtain ⟨a, aLen, checked, aFree⟩ := replay_readfree tagOneGuard.1 (position.image entry) pc position.running cmpLive
  obtain ⟨b, bLen, branched, bFree⟩ := replay_readfree tagOneGuard.2 (cmpMem.symm ▸ position.image entry)
    cmpPC cmpLive live
  exact ⟨final, a ++ b, by simp [aLen, bLen], checked.append branched, aFree.append bFree, finalPC,
    by rw [effect, cmp], by rw [effect, cmp], live⟩

private def copyOnePrefix : List (Nat × Instr) :=
  [(208, ⟨.mov .d (.reg .rdi) (.reg .rax), 2⟩),
   (210, ⟨.shift .shr .d (.reg .rdi) (.imm8 2), 3⟩),
   (213, ⟨.bin .and .d (.reg .rdi) (.imm 7), 3⟩),
   (216, ⟨.bin .add .d (.reg .rdi) (.imm 4), 3⟩),
   (219, ⟨.shift .shr .d (.reg .rax) (.imm8 5), 3⟩),
   (222, ⟨.shift .shl .d (.reg .rax) (.imm8 8), 3⟩)]

private theorem copyOnePrefix_image :
    copyOnePrefix.all (fun (offset, instruction) => decide (AtEncoding offset instruction)) = true := by decide +kernel

private def copyOneStates : List Nat := [208, 210, 213, 216, 219, 222, 225]

private def arithmeticPrefix (current : Cpu) (count : Nat) : Cpu :=
  replaySegment (copyOnePrefix.take count) current

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
private theorem arithmetic_view (initial current : Cpu) (count : Nat) (inside : count ≤ 6)
    (running : current.ms = none) (pc : current.rip = initial.rip + 208#64) :
    let next := arithmeticPrefix current count
    next.rip = initial.rip + BitVec.ofNat 64 copyOneStates[count]! ∧ next.mem = current.mem ∧ next.ms = none := by
  have cases : count = 0 ∨ count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 ∨ count = 5 ∨ count = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [arithmeticPrefix, replaySegment, copyOnePrefix, copyOneStates, step, Cpu.stopped, running,
      Op.lockIllegal, Operand.isMem, wellFormed2, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set, Flags.shiftCount,
      BitVec.add_assoc, pc]

private theorem arithmetic_pc_index (index : Nat) (inside : index < 6) :
    (copyOnePrefix[index]!).1 = copyOneStates[index]! := by
  have all : ∀ i : Fin 6, (copyOnePrefix[i.val]!).1 = copyOneStates[i.val]! := by decide
  exact all ⟨index, inside⟩

private theorem replay_arithmetic_prefix {initial : CallState} {current : Cpu} (count : Nat) (inside : count ≤ 6)
    (loaded : ImageLoaded initial.cpu.rip current.mem) (running : current.ms = none)
    (pc : current.rip = initial.cpu.rip + 208#64) :
    ∃ trace, trace.length = count ∧ Traced initial.cpu.rip trace current (arithmeticPrefix current count) ∧ ReadFree trace := by
  induction count with
  | zero => exact ⟨[], rfl, .done _, ReadFree.nil⟩
  | succ count ih =>
    obtain ⟨trace, length, path, priorFree⟩ := ih (by omega)
    have bounded : count < copyOnePrefix.length := by
      have size : copyOnePrefix.length = 6 := rfl
      omega
    let site := copyOnePrefix[count]!
    let before := arithmeticPrefix current count
    have view := arithmetic_view initial.cpu current count (by omega) running pc
    have next := arithmetic_view initial.cpu current (count + 1) inside running pc
    have membership : site ∈ copyOnePrefix := by
      unfold site
      rw [getElem!_pos copyOnePrefix count bounded]
      exact List.getElem_mem _
    have encoding : AtEncoding site.1 site.2 :=
      of_decide_eq_true (List.all_eq_true.mp copyOnePrefix_image site membership)
    have atSite : before.rip = initial.cpu.rip + BitVec.ofNat 64 site.1 := by
      have offset : site.1 = copyOneStates[count]! := arithmetic_pc_index count (by omega)
      rw [offset]
      exact view.1
    have successor : arithmeticPrefix current (count + 1) = step site.2 before := by
      unfold arithmeticPrefix replaySegment
      rw [List.take_succ_eq_append_getElem bounded, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      unfold site
      rw [getElem!_pos copyOnePrefix count bounded]
      rfl
    have stepLive : (step site.2 before).ms = none := successor ▸ next.2.2
    have readOnly : dataSite site.1 = .none := by
      have every : copyOnePrefix.all (fun site => dataSite site.1 == .none) = true := by decide +kernel
      exact beq_iff_eq.mp (List.all_eq_true.mp every site membership)
    obtain ⟨last, size, ran, stepFree⟩ := replay_readfree encoding (view.2.1.symm ▸ loaded) atSite view.2.2 stepLive
      (by rw [readOnly]; exact True.intro)
    rw [← successor] at ran
    exact ⟨trace ++ last, by simp [length, size], path.append ran, priorFree.append stepFree⟩


private def t32 (x : Val) : Val := Value.trunc .d x

private def oneCopyLengthBits (tag : BitVec 8) : Val :=
  t32 (t32 (t32 (t32 (t32 (tag.zeroExtend 64) >>> 2) &&& 7) + 4))

private def oneCopyHighBits (tag : BitVec 8) : Val :=
  t32 (t32 (t32 (tag.zeroExtend 64) >>> 5) <<< 8)

private theorem fixedOneCopyArithmetic :
    ∀ t : Fin 256,
      oneCopyLengthBits (BitVec.ofNat 8 t.val) = BitVec.ofNat 64 (4 + (t.val / 4) % 8) ∧
      oneCopyHighBits (BitVec.ofNat 8 t.val) = BitVec.ofNat 64 (t.val / 32 * 256) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
private theorem arithmetic_words (current : Cpu) (tag : BitVec 8) (running : current.ms = none)
    (value : current.regs.rax = tag.zeroExtend 64) :
    let final := arithmeticPrefix current 6
    final.regs.rdi = oneCopyLengthBits tag ∧ final.regs.rax = oneCopyHighBits tag ∧
      final.regs.rdx = current.regs.rdx ∧ final.regs.r8 = current.regs.r8 ∧
      final.regs.r9 = current.regs.r9 ∧ final.regs.r10 = current.regs.r10 ∧ final.regs.r11 = current.regs.r11 ∧
      final.regs.rsp = current.regs.rsp := by
  simp [arithmeticPrefix, replaySegment, copyOnePrefix, step, Cpu.stopped, running, Op.lockIllegal,
    Operand.isMem, wellFormed2, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set, Flags.shiftCount, Flags.addResult,
    Value.writeView, value, t32, oneCopyLengthBits, oneCopyHighBits,
    show Value.trunc .d 7#64 = 7#64 from rfl, show Value.trunc .d 4#64 = 4#64 from rfl]


private def offsetByte : Instr := ⟨.movx .zero .d .b .rsi (.mem {base := some .rdx}), 3⟩
private def offsetJoin : Instr := ⟨.bin .or .d (.reg .rsi) (.reg .rax), 2⟩
private def stepInput : Instr := ⟨.un .inc .q (.reg .rdx), 3⟩
private def checkOffset : Instr := ⟨.jmp (.rel 45), 2⟩

private theorem suffixImage :
    AtEncoding 225 offsetByte ∧ AtEncoding 228 offsetJoin ∧ AtEncoding 230 stepInput ∧ AtEncoding 233 checkOffset := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem offset_nat (tag byte : BitVec 8) :
    (BitVec.ofNat 64 (tag.toNat / 32 * 256) ||| byte.zeroExtend 64) =
      BitVec.ofNat 64 (tag.toNat / 32 * 256 + byte.toNat) := by
  have tagSize := tag.isLt
  have byteSize := byte.isLt
  have highSize : tag.toNat / 32 * 256 < 2 ^ 64 := by omega
  have sumSize : tag.toNat / 32 * 256 + byte.toNat < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt highSize, Nat.mod_eq_of_lt sumSize, Nat.mod_eq_of_lt (by omega : byte.toNat < 2 ^ 64)]
  rw [← Nat.shiftLeft_eq (tag.toNat / 32) 8]
  exact (Nat.shiftLeft_add_eq_or_of_lt byteSize _).symm

set_option linter.unusedSimpArgs false in
private theorem join_offset (state : Cpu) (tag byte : BitVec 8) (live : state.ms = none)
    (high : state.regs.rax = BitVec.ofNat 64 (tag.toNat / 32 * 256))
    (low : state.regs.rsi = byte.zeroExtend 64) :
    let next := step offsetJoin state
    next.regs = state.regs.set .rsi (BitVec.ofNat 64 (tag.toNat / 32 * 256 + byte.toNat)) ∧
      next.rip = state.rip + 2 ∧ next.mem = state.mem ∧ next.ms = none := by
  have tagSize := tag.isLt
  have byteSize := byte.isLt
  have included (value : Nat) (small : value < 2048) :
      Value.trunc .d (BitVec.ofNat 64 value) = BitVec.ofNat 64 value := by
    apply trunc_small
    simp only [Size.bits, BitVec.toNat_ofNat]
    omega
  have includedByte : Value.trunc .d (byte.zeroExtend 64) = byte.zeroExtend 64 := by
    apply trunc_small
    simp only [Size.bits, BitVec.zeroExtend, BitVec.toNat_setWidth]
    omega
  have joined : byte.zeroExtend 64 ||| BitVec.ofNat 64 (tag.toNat / 32 * 256) =
      BitVec.ofNat 64 (tag.toNat / 32 * 256 + byte.toNat) := by
    rw [BitVec.or_comm, offset_nat]
  simp [offsetJoin, step, Cpu.stopped, live, Op.lockIllegal, Operand.isMem, wellFormed2, Cpu.readOperand,
    Cpu.getReg, Cpu.setRip, Cpu.setReg, Cpu.writeOperand, Cpu.setFlags, Cpu.undefBit, Regs.get,
    Value.writeView, high, low, included _ (by omega : tag.toNat / 32 * 256 < 2048), includedByte,
    joined, included _ (by omega : tag.toNat / 32 * 256 + byte.toNat < 2048)]

set_option linter.unusedSimpArgs false in
private theorem next_check (state : Cpu) (running : state.ms = none)
    (target : canonical (state.rip + 2#64 + 45#64) = true) :
    step checkOffset state = { state with rip := state.rip + 2#64 + 45#64 } := by
  simp [checkOffset, step, Cpu.stopped, running, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, target]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem replay_copy_one_field {initial : CallState} {current : Cpu} {tag : BitVec 8}
    (entry : CallEntry initial) (image : ImageLoaded initial.cpu.rip current.mem)
    (running : current.ms = none) (pc : current.rip = initial.cpu.rip + 208#64)
    (tagged : current.regs.rax = tag.zeroExtend 64)
    (readable : SourceByte initial.cpu current.regs.rdx) :
    ∃ final trace, trace.length = 10 ∧ Traced initial.cpu.rip trace current final ∧
      (∀ prior, ScopedReads initial.cpu prior trace) ∧
      metadataTrace initial.cpu trace = [(initial.cpu.mem.readN current.regs.rdx (1)).toNat] ∧
      final.rip = initial.cpu.rip + 280#64 ∧
      final.regs.rdi = BitVec.ofNat 64 (4 + (tag.toNat / 4) % 8) ∧
      final.regs.rsi = BitVec.ofNat 64 (tag.toNat / 32 * 256 + (current.mem.read current.regs.rdx).toNat) ∧
      final.regs.rdx = current.regs.rdx + 1#64 ∧ final.regs.r8 = current.regs.r8 ∧
      final.regs.r9 = current.regs.r9 ∧ final.regs.r10 = current.regs.r10 ∧ final.regs.r11 = current.regs.r11 ∧
      final.regs.rsp = current.regs.rsp ∧ final.mem = current.mem ∧ final.ms = none := by
  let prefixState := arithmeticPrefix current 6
  have prefixView := arithmetic_view initial.cpu current 6 (by decide) running pc
  obtain ⟨prefixTrace, prefixLen, prefixRun, prefixFree⟩ := replay_arithmetic_prefix 6 (by decide) image running pc
  have words := arithmetic_words current tag running tagged
  change prefixState.regs.rdi = _ ∧ prefixState.regs.rax = _ ∧ prefixState.regs.rdx = _ ∧
    prefixState.regs.r8 = _ ∧ prefixState.regs.r9 = _ ∧ prefixState.regs.r10 = _ ∧ prefixState.regs.r11 = _ ∧ prefixState.regs.rsp = _ at words
  have arithmetic := fixedOneCopyArithmetic ⟨tag.toNat, tag.isLt⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at arithmetic
  have highPC : prefixState.rip = initial.cpu.rip + 225#64 := prefixView.1
  have hi : prefixState.regs.rax = BitVec.ofNat 64 (tag.toNat / 32 * 256) := words.2.1.trans arithmetic.2
  let byte := current.mem.read current.regs.rdx
  let loaded := step offsetByte prefixState
  have loadedEffect : loaded = { prefixState with
      regs := prefixState.regs.set .rsi (byte.zeroExtend 64)
      rip := initial.cpu.rip + 228#64 } := by
    change step ⟨.movx .zero .d .b .rsi (.mem {base := some .rdx}), 3⟩ prefixState = _
    rw [load_byte _ _ _ _ prefixView.2.2]
    have loadedByte : prefixState.mem.read (prefixState.regs.get .rdx) = byte := by
      change prefixState.mem.read prefixState.regs.rdx = _
      rw [prefixView.2.1, words.2.2.1]
    rw [loadedByte, highPC, BitVec.add_assoc]
    rfl
  have loadLive : loaded.ms = none := by rw [loadedEffect]; exact prefixView.2.2
  have loadMem : loaded.mem = current.mem := by rw [loadedEffect]; exact prefixView.2.1
  have loadPC : loaded.rip = initial.cpu.rip + 228#64 := by rw [loadedEffect]
  have loadHi : loaded.regs.rax = BitVec.ofNat 64 (tag.toNat / 32 * 256) := by rw [loadedEffect]; exact hi
  have loadLo : loaded.regs.rsi = byte.zeroExtend 64 := by rw [loadedEffect]; rfl
  let joined := step offsetJoin loaded
  have join := join_offset loaded tag byte loadLive loadHi loadLo
  change joined.regs = _ ∧ joined.rip = _ ∧ joined.mem = _ ∧ joined.ms = _ at join
  have joinedPC : joined.rip = initial.cpu.rip + 230#64 := by
    rw [join.2.1, loadPC, BitVec.add_assoc]
    rfl
  have joinedMem : joined.mem = current.mem := join.2.2.1.trans loadMem
  let advanced := step stepInput joined
  have inc := increment joined .rdx 3 join.2.2.2
  change advanced = _ at inc
  have advancedPC : advanced.rip = initial.cpu.rip + 233#64 := by
    rw [inc]
    change joined.rip + 3#64 = _
    rw [joinedPC, BitVec.add_assoc]
    rfl
  have advancedMem : advanced.mem = current.mem := by rw [inc]; exact joinedMem
  have advancedLive : advanced.ms = none := by rw [inc]; exact join.2.2.2
  have target : canonical (advanced.rip + 2#64 + 45#64) = true := by
    rw [advancedPC, BitVec.add_assoc, BitVec.add_assoc]
    exact code_address entry (show 280 < 385 by decide)
  let final := step checkOffset advanced
  have ended := next_check advanced advancedLive target
  change final = _ at ended
  have finalLive : final.ms = none := by rw [ended]; exact advancedLive
  have finalPC : final.rip = initial.cpu.rip + 280#64 := by
    rw [ended]
    change advanced.rip + 2#64 + 45#64 = _
    rw [advancedPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  let a := [(exactSite 225).accesses prefixState]
  have loadTrace := replay_exact_event suffixImage.1 (prefixView.2.1.symm ▸ image) highPC prefixView.2.2 loadLive
  have aScope (prior : List Val) : ScopedReads initial.cpu prior a := by
    unfold a
    rw [encoding_accesses suffixImage.1]
    change ScopedReads initial.cpu prior [[⟨.fetch, prefixState.rip, (exactSite 225).bytes.length⟩,
      ⟨.read, prefixState.regs.rdx, 1⟩]]
    apply externalReadGroup
    rw [event_site_at (show 225 < 385 by decide) highPC]
    intro lane fits
    obtain rfl : lane = 0 := by omega
    rw [BitVec.add_zero, words.2.2.1]
    exact readable
  obtain ⟨b, bn, joinTrace, bFree⟩ := replay_readfree suffixImage.2.1 (loadMem.symm ▸ image) loadPC loadLive join.2.2.2
  obtain ⟨c, cn, incTrace, cFree⟩ := replay_readfree suffixImage.2.2.1 (joinedMem.symm ▸ image) joinedPC join.2.2.2 advancedLive
  obtain ⟨d, dn, endTrace, dFree⟩ := replay_readfree suffixImage.2.2.2 (advancedMem.symm ▸ image) advancedPC advancedLive finalLive
  have decodedRegs : final.regs =
      (prefixState.regs.set .rsi (BitVec.ofNat 64 (tag.toNat / 32 * 256 + byte.toNat))).set
      .rdx (current.regs.rdx + 1#64) := by
    rw [ended, inc, join.1, loadedEffect]
    change ((prefixState.regs.set .rsi (BitVec.ofNat 64 (tag.toNat / 32 * 256 + byte.toNat))).set
      .rdx (prefixState.regs.rdx + 1#64)) = _
    rw [words.2.2.1]
  refine ⟨final, prefixTrace ++ a ++ b ++ c ++ d, by simp [a, prefixLen, bn, cn, dn],
    (((prefixRun.append loadTrace).append joinTrace).append incTrace).append endTrace, ?_, ?_, finalPC,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [ended]; exact advancedMem, finalLive⟩
  · have assembled := ScopedReads.append_any prefixFree.scopedReads aScope
    have two := ScopedReads.append_any assembled bFree.scopedReads
    have three := ScopedReads.append_any two cFree.scopedReads
    exact ScopedReads.append_any three dFree.scopedReads
  · have data := site_metadata_only (initial := initial.cpu) suffixImage.1
      (show dataSite 225 = .metadata 1 by decide) highPC (by decide)
    change metadataTrace initial.cpu a = _ at data
    rw [words.2.2.1] at data
    simp only [metadataTrace_append, List.nil_append, List.append_nil, data, prefixFree.metadata_none, bFree.metadata_none,
      cFree.metadata_none, dFree.metadata_none]
  · rw [decodedRegs]
    exact words.1.trans arithmetic.1
  · rw [decodedRegs]
    rfl
  · rw [decodedRegs]
    rfl
  · rw [decodedRegs]
    exact words.2.2.2.1
  · rw [decodedRegs]
    exact words.2.2.2.2.1
  · rw [decodedRegs]
    exact words.2.2.2.2.2.1
  · rw [decodedRegs]
    exact words.2.2.2.2.2.2.1
  · rw [decodedRegs]
    exact words.2.2.2.2.2.2.2


end Snappy.UncompressBlock.X86_64
