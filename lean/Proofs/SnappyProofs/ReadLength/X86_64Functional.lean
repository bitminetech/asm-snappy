import SnappyProofs.ReadLength.X86_64Loop

namespace Snappy.ReadLength.X86_64
open X86

def returnWordApart (stack output : Val) : Prop :=
  ∀ i < 8, ∀ j < 16,
    stack + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j

private theorem readByteAfterStore (m : Mem) (dst value address : Val) (count : Nat)
    (apart : ∀ i < count, address ≠ dst + BitVec.ofNat 64 i) :
    (m.writeN dst value count).read address = m.read address := by
  induction count generalizing m dst value with
  | zero => rfl
  | succ count ih =>
    rw [Mem.writeN, ih]
    · apply Mem.read_write_ne
      simpa using apart 0 (by omega)
    · intro i bound
      change address ≠ dst + 1#64 + BitVec.ofNat 64 i
      simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using
        apart (i + 1) (by omega)

theorem returnWordAfterPublish (mem : Mem) (stack output value used : Val)
    (apart : returnWordApart stack output) :
    ((mem.writeSize .q output value).writeSize .q (output + 8#64) used).readSize .q stack =
      mem.readSize .q stack := by
  apply Mem.readN_congr
  intro i bound
  have offset : i < 8 := bound
  change ((mem.writeN output value 8).writeN (output + 8#64) used 8).read
    (stack + BitVec.ofNat 64 i) = _
  rw [readByteAfterStore, readByteAfterStore]
  · intro j hj
    exact apart i offset j (by omega)
  · intro j hj
    have away := apart i offset (8 + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at away

def plausibleReturn (s : Cpu) : Bool := canonical (s.mem.readSize .q s.regs.rsp)

theorem markOK (s : Cpu) (live : s.ms = none) :
    let next := step (zeroReg .rax 2) s
    next.regs.rax = 0 ∧ next.regs.rsp = s.regs.rsp ∧ next.mem = s.mem ∧ next.ms = none := by
  have zero : Value.trunc .d 0#64 = 0#64 := by decide +kernel
  simp [zeroReg, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Value.writeView, Regs.get, Regs.set, zero]

theorem markCorrupt (s : Cpu) (live : s.ms = none) :
    let next := step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ s
    next.regs.rax = 2#64 ∧ next.regs.rsp = s.regs.rsp ∧ next.mem = s.mem ∧ next.ms = none := by
  have two : Value.trunc .d 2#64 = 2#64 := by decide +kernel
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Value.writeView, Regs.set, two]

def finish (base : Val) (s : Cpu) : Cpu :=
  if s.rip = base + 63#64 then
    step ⟨.ret, 1⟩ (step (zeroReg .rax 2) (writePair s))
  else
    step ⟨.ret, 1⟩ (step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ s)

def execute (base : Val) (s : Cpu) : Cpu :=
  finish base (loopExecution base 5 (entered s))

set_option maxHeartbeats 2000000 in
/-- The decoded x86-64 callable leaf agrees with EthLib for every input list.
This result includes the exact two success stores, refusal preservation,
and consumption of only the existing caller return word. -/
theorem execute_result (base : Val) (s : Cpu) (input : List UInt8)
    (running : s.ms = none) (pc : s.rip = base)
    (canonicalLoop : canonical (base + 15#64) = true)
    (canonicalGroup : canonical (base + 38#64) = true)
    (canonicalSuccess : canonical (base + 63#64) = true)
    (canonicalCorrupt : canonical (base + 73#64) = true)
    (canonicalReturn : plausibleReturn s = true)
    (count : (s.mem.readSize .q (s.regs.rdi + 8#64)).toNat = input.length)
    (bytes : ∀ j b, input[j]? = some b →
      s.mem.read (s.mem.readSize .q s.regs.rdi + BitVec.ofNat 64 j) = b.toBitVec)
    (apart : returnWordApart s.regs.rsp s.regs.rsi) :
    let final := execute base s
    final.ms = none ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8#64 ∧
    match SnappyReference.readLength input with
    | none => final.regs.rax = 2#64 ∧ final.mem = s.mem
    | some (n, used) => final.regs.rax = 0 ∧
      final.mem = (s.mem.writeSize .q s.regs.rsi (BitVec.ofNat 64 n)).writeSize .q
        (s.regs.rsi + 8#64) (BitVec.ofNat 64 used) := by
  have returns : canonical (s.mem.readSize .q s.regs.rsp) = true := canonicalReturn
  let start := entered s
  obtain ⟨source, extent, zeroV, zeroS, zeroC, output, stack, loopPC, oldMem, live⟩ :=
    enter_effect s running
  have span : loopInput start 0 input := by
    refine ⟨by rw [zeroC]; rfl, by rw [extent, count, Nat.zero_add], ?_⟩
    intro j b h
    rw [oldMem, source, Nat.zero_add]
    exact bytes j b h
  obtain ⟨loopFrame, loopResult⟩ :=
    run_loop 5 start 0 input live (by rwa [pc] at loopPC) canonicalLoop canonicalGroup
      canonicalSuccess canonicalCorrupt (by decide) (by decide) span
      (by rw [zeroS]; rfl) (by rw [zeroV]; decide)
  let latest := loopExecution base 5 start
  obtain ⟨preserved, live', _, _, output', stack'⟩ := loopFrame
  have memBefore : latest.mem = s.mem := preserved.trans oldMem
  have spBefore : latest.regs.rsp = s.regs.rsp := stack'.trans stack
  have outBefore : latest.regs.rsi = s.regs.rsi := output'.trans output
  rw [zeroV] at loopResult
  change (match Snappy.ReadLength.scan 5 0 input with
    | none => latest.rip = base + 73#64
    | some (value, suffix) => latest.rip = base + 63#64 ∧
      latest.regs.r8.toNat = value ∧ latest.regs.r9.toNat = 0 + (input.length - suffix.length)) at loopResult
  rw [← Snappy.ReadLength.scan_result]
  cases reference : Snappy.ReadLength.scan 5 0 input with
  | none =>
    simp only [reference] at loopResult
    have bad : latest.rip ≠ base + 63#64 := by
      rw [loopResult]
      exact diffOffset base _ _ (by decide)
    let marked := step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ latest
    obtain ⟨status, spAfter, memAfter, runningAfter⟩ := markCorrupt latest live'
    have retAddress : marked.mem.readSize .q marked.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      rw [memAfter, memBefore, spAfter, spBefore]
    obtain ⟨rip, sp, resultStatus, memory, finalRunning⟩ :=
      return_effect marked runningAfter (retAddress.symm ▸ returns)
    simp only [execute, finish, show loopExecution base 5 (entered s) = latest by rfl,
      ite_eq_right bad, Option.map_none]
    exact ⟨finalRunning, rip.trans retAddress,
      sp.trans (congrArg (· + 8#64) (spAfter.trans spBefore)), resultStatus.trans status,
      memory.trans (memAfter.trans memBefore)⟩
  | some pair =>
    obtain ⟨n, suffix⟩ := pair
    simp only [reference, Nat.zero_add] at loopResult
    obtain ⟨success, value, used⟩ := loopResult
    have valueWord : latest.regs.r8 = BitVec.ofNat 64 n := by
      rw [← value, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have usedWord : latest.regs.r9 = BitVec.ofNat 64 (input.length - suffix.length) := by
      rw [← used, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    let published := writePair latest
    obtain ⟨newMem, regs, _, ready⟩ := publish_effect latest live'
    let marked := step (zeroReg .rax 2) published
    obtain ⟨status, spAfter, memAfter, runningAfter⟩ := markOK published ready
    have retAddress : marked.mem.readSize .q marked.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      rw [memAfter, newMem, spAfter, regs, memBefore, outBefore, spBefore]
      exact returnWordAfterPublish _ _ _ _ _ apart
    obtain ⟨rip, sp, resultStatus, memory, finalRunning⟩ :=
      return_effect marked runningAfter (retAddress.symm ▸ returns)
    have exactMem := memory.trans memAfter
    rw [newMem, memBefore, outBefore, valueWord, usedWord] at exactMem
    simp only [execute, finish, show loopExecution base 5 (entered s) = latest by rfl,
      ite_eq_left success, Option.map_some]
    have publishedSP : published.regs.rsp = s.regs.rsp := by rw [regs, spBefore]
    exact ⟨finalRunning, rip.trans retAddress,
      sp.trans (congrArg (· + 8#64) (spAfter.trans publishedSP)), resultStatus.trans status, exactMem⟩

end Snappy.ReadLength.X86_64
