import X86.Semantics
import SnappyProofs.CompressSize.EthLib

namespace Snappy.CompressSize.X86_64

open X86

private theorem trunc64 (v : Val) : Value.trunc .q v = v := by
  change v &&& BitVec.allOnes 64 = v
  exact BitVec.and_allOnes

/-- The unsigned division model accepts a zero high dividend word and divisor 6. -/
theorem division_does_not_fault (count : Val) :
    Value.divPairU .q 0#64 count 6#64 =
      some (count / 6, BitVec.ofNat 64 (count.toNat % 6)) := by
  have wide := count.isLt
  have bounded : ¬2 ^ 64 ≤ count.toNat / 6 := by omega
  simp [Value.divPairU, Value.dividendU, Value.uval, Size.bits, bounded]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat]
  change (count.toNat / 6) % 2 ^ 64 = count.toNat / 6
  exact Nat.mod_eq_of_lt (by omega)

/-- The original x86 instruction retires and sets RAX to the quotient. The
statement quantifies over the undefined-flags oracle of the pinned model. -/
theorem division_instruction (s : Cpu) (live : s.ms = none)
    (high : s.getReg .q .rdx = 0) (divisor : s.getReg .q .rcx = 6) :
    let out := step ⟨.muldiv .div .q (.reg .rcx), 3⟩ s
    out.ms = none ∧ out.getReg .q .rax = s.getReg .q .rax / 6 ∧
      out.rip = s.rip + 3 ∧ out.mem = s.mem := by
  have highRaw : s.regs.rdx = 0 := by simpa [Cpu.getReg, Regs.get, trunc64] using high
  have divisorRaw : s.regs.rcx = 6 := by simpa [Cpu.getReg, Regs.get, trunc64] using divisor
  simp [step, Cpu.stopped, live, Cpu.mdHi, Cpu.readOperand, highRaw, divisorRaw,
    division_does_not_fault, Cpu.undefBit, Cpu.setRip, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg,
    Cpu.getReg, Regs.get, Regs.set, Value.writeView]

private def memArg (base : GPR) (disp : Val) : Operand :=
  .mem { base := some base, disp }

def countWord (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 16#64)
private def loadCount : Instr := ⟨.mov .q (.reg .rax) (memArg .rdi 16), 4⟩
private def loadLimit : Instr := ⟨.mov .d (.reg .rcx) (.imm 0xffffffff), 5⟩
private def compareLimit : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
private def refuseLarge : Instr := ⟨.jcc .a 26, 2⟩
private def saveCount : Instr := ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
private def zeroHigh : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def loadDivisor : Instr := ⟨.mov .d (.reg .rcx) (.imm 6), 5⟩
private def divide : Instr := ⟨.muldiv .div .q (.reg .rcx), 3⟩
private def addCount : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩
private def addOverhead : Instr := ⟨.bin .add .q (.reg .rax) (.imm 56), 4⟩
private def storeSize : Instr := ⟨.mov .q (memArg .rsi 0) (.reg .rax), 3⟩
private def successStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def refusalStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 3), 5⟩
private def ret : Instr := ⟨.ret, 1⟩

/-- Execute the decoded Linux leaf. The actual JA selects the next
instruction, with RIP serving as the dispatch key. -/
def execute (s : Cpu) : Cpu :=
  let beforeBranch := step compareLimit (step loadLimit (step loadCount s))
  let branched := step refuseLarge beforeBranch
  if branched.rip = s.rip + 14#64 then
    let prepared := step loadDivisor (step zeroHigh (step saveCount branched))
    let calculated := step addOverhead (step addCount (step divide prepared))
    step ret (step successStatus (step storeSize calculated))
  else step ret (step refusalStatus branched)

private theorem sub_zero_iff (x y : Val) : x - y = 0#64 ↔ x = y := by
  constructor
  · intro h
    have moved := congrArg (fun a => a + y) h
    simpa only [BitVec.zero_add, BitVec.sub_add_cancel] using moved
  · rintro rfl
    simp

private theorem branch_condition (count : Val) (flags : Flags) :
    Cc.a.eval (Flags.sub .q count 0xffffffff#64 flags) =
      decide (2 ^ 32 ≤ count.toNat) := by
  have equal : count = 0xffffffff#64 ↔ count.toNat = 4294967295 := by
    constructor
    · rintro rfl
      rfl
    · intro h
      exact BitVec.eq_of_toNat_eq h
  have unsignedLimit : (0xffffffff#64).toNat = 4294967295 := rfl
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subCF, Value.uval, trunc64,
    Flags.subResult, Value.isZero, unsignedLimit]
  by_cases small : count.toNat < 4294967295
  · have fits : ¬2 ^ 32 ≤ count.toNat := by omega
    simp [small, fits]
  · by_cases boundary : count.toNat = 4294967295
    · have same := equal.mpr boundary
      simp [same]
    · have large : 2 ^ 32 ≤ count.toNat := by omega
      have gap : count - 0xffffffff#64 ≠ 0#64 :=
        fun z => boundary (equal.mp ((sub_zero_iff count _).mp z))
      simp [small, large, gap]

/-- The first three operations only write volatile registers and flags. -/
private theorem comparePrefix (s : Cpu) (live : s.ms = none) :
    step compareLimit (step loadLimit (step loadCount s)) =
      { s with
        regs := { s.regs with rax := countWord s, rcx := 0xffffffff#64 }
        rip := s.rip + 12#64
        flags := Flags.sub .q (countWord s) 0xffffffff#64 s.flags } := by
  have limit : Value.trunc .d 0xffffffff#64 = 0xffffffff#64 := by decide +kernel
  simp [limit, loadCount, loadLimit, compareLimit, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.getReg, Cpu.setReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
    Cpu.setRip, Cpu.setFlags, Value.writeView, Regs.get, Regs.set, memArg, Ea.addr, Ea.offset,
    countWord, BitVec.add_assoc]

private theorem selected (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 40#64) = true) :
    step refuseLarge (step compareLimit (step loadLimit (step loadCount s))) =
      { s with
        regs := { s.regs with rax := countWord s, rcx := 0xffffffff#64 }
        rip := if 2 ^ 32 ≤ (countWord s).toNat then s.rip + 40#64 else s.rip + 14#64
        flags := Flags.sub .q (countWord s) 0xffffffff#64 s.flags } := by
  rw [comparePrefix s live]
  simp [refuseLarge, step, Cpu.stopped, live, branch_condition, Cpu.setRipChecked,
    Cpu.setRip, BitVec.add_assoc, target]
  split <;> rfl

/-- A little-endian output word cannot overwrite a disjoint caller return word. -/
def WordsDisjoint (left right : Val) : Prop :=
  ∀ i < 8, ∀ j < 8, left + BitVec.ofNat 64 i ≠ right + BitVec.ofNat 64 j

private theorem otherByte (m : Mem) (base value addr : Val) (count : Nat)
    (apart : ∀ i < count, addr ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value count).read addr = m.read addr := by
  induction count generalizing m base value with
  | zero => rfl
  | succ count ih =>
    rw [Mem.writeN, ih]
    · apply Mem.read_write_ne
      simpa using apart 0 (by omega)
    · intro i bound
      change addr ≠ base + 1#64 + BitVec.ofNat 64 i
      simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using
        apart (i + 1) (by omega)

private theorem returnWord_after_store (s : Cpu) (value : Val)
    (apart : WordsDisjoint s.regs.rsp s.regs.rsi) :
    (s.mem.writeSize .q s.regs.rsi value).readSize .q s.regs.rsp =
      s.mem.readSize .q s.regs.rsp := by
  apply Mem.readN_congr
  intro i inside
  exact otherByte s.mem _ _ _ 8 (apart i inside)

private theorem execute_ret (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ret s =
      { s with regs := { s.regs with rsp := s.regs.rsp + 8#64 }
               rip := s.mem.readSize .q s.regs.rsp } := by
  simp [ret, step, Cpu.stopped, live, Cpu.setReg, Cpu.readMem, Regs.get, Regs.set,
    Value.writeView, target]

set_option maxHeartbeats 2000000 in
/-- Result of the actual decoded leaf for both the accepted and oversized
inputs, with the memory effect and preserved nonvolatile registers. -/
theorem execute_result (s : Cpu) (live : s.ms = none)
    (branchTarget : canonical (s.rip + 40#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (apart : WordsDisjoint s.regs.rsp s.regs.rsi) :
    let n := countWord s
    let out := execute s
    out.ms = none ∧ out.rip = s.mem.readSize .q s.regs.rsp ∧
      out.regs.rsp = s.regs.rsp + 8#64 ∧
      out.regs.rax = (if 2 ^ 32 ≤ n.toNat then 3#64 else 0#64) ∧
      out.mem = (if 2 ^ 32 ≤ n.toNat then s.mem
        else s.mem.writeSize .q s.regs.rsi (n / 6#64 + n + 56#64)) ∧
      out.regs.rbx = s.regs.rbx ∧ out.regs.rbp = s.regs.rbp ∧
      out.regs.r12 = s.regs.r12 ∧ out.regs.r13 = s.regs.r13 ∧
      out.regs.r14 = s.regs.r14 ∧ out.regs.r15 = s.regs.r15 ∧ out.xmm = s.xmm := by
  dsimp only
  have branch := selected s live branchTarget
  have different : s.rip + 40#64 ≠ s.rip + 14#64 := by
    intro e
    have sub := congrArg (fun addr => addr - s.rip) e
    exact (by decide : 40#64 ≠ 14#64)
      (by simpa only [BitVec.add_comm s.rip, BitVec.add_sub_cancel] using sub)
  by_cases large : 2 ^ 32 ≤ (countWord s).toNat
  · dsimp only [execute]
    rw [branch, ite_eq_left large]
    dsimp only
    rw [ite_eq_right different]
    let branched := { s with
      regs := { s.regs with rax := countWord s, rcx := 0xffffffff#64 }
      rip := s.rip + 40#64
      flags := Flags.sub .q (countWord s) 0xffffffff#64 s.flags }
    let refused := { branched with
      regs := { branched.regs with rax := 3#64 }
      rip := s.rip + 45#64 }
    have status : step refusalStatus branched = refused := by
      have imm : Value.trunc .d 3#64 = 3#64 := by decide +kernel
      simp [imm, branched, refused, refusalStatus, step, Cpu.stopped, live, wellFormed2,
        Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.writeView,
        Regs.set, Cpu.setRip, BitVec.add_assoc]
    change let out := step ret (step refusalStatus branched); _
    dsimp only
    rw [status, execute_ret refused live returnTarget, ite_eq_left large, ite_eq_left large]
    exact ⟨live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [execute]
    rw [branch, ite_eq_right large]
    dsimp only
    rw [ite_eq_left rfl]
    let branched := { s with
      regs := { s.regs with rax := countWord s, rcx := 0xffffffff#64 }
      rip := s.rip + 14#64
      flags := Flags.sub .q (countWord s) 0xffffffff#64 s.flags }
    let prepared := step loadDivisor (step zeroHigh (step saveCount branched))
    let value := countWord s / 6#64 + countWord s + 56#64
    let status := step successStatus (step storeSize (step addOverhead (step addCount
      (step divide prepared))))
    have result : status.ms = none ∧ status.regs = { s.regs with
         rax := 0#64, rcx := 6#64, rdx := BitVec.ofNat 64 ((countWord s).toNat % 6),
         r8 := countWord s } ∧ status.mem = s.mem.writeSize .q s.regs.rsi value ∧
         status.xmm = s.xmm := by
      have zero : Value.trunc .d 0#64 = 0#64 := by decide +kernel
      have six : Value.trunc .d 6#64 = 6#64 := by decide +kernel
      simp [zero, six, status, prepared, branched, saveCount, zeroHigh, loadDivisor, divide,
        addCount, addOverhead, storeSize, successStatus, step, Cpu.stopped, live, wellFormed2,
        Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
        Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Cpu.mdHi, Cpu.setMdPair, Cpu.writeMem,
        Value.writeView, Flags.addResult, Regs.get, Regs.set, memArg, Ea.addr, Ea.offset,
        division_does_not_fault, value, BitVec.add_assoc]
    obtain ⟨ok, regs, memory, xmm⟩ := result
    have retWord : status.mem.readSize .q status.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      rw [regs, memory]
      exact returnWord_after_store s value apart
    have returns : canonical (status.mem.readSize .q status.regs.rsp) = true :=
      retWord.symm ▸ returnTarget
    change let out := step ret status; _
    dsimp only
    rw [execute_ret status ok returns, retWord, ite_eq_right large, ite_eq_right large]
    rw [regs]
    exact ⟨ok, rfl, rfl, rfl, memory, rfl, rfl, rfl, rfl, rfl, rfl, xmm⟩

/-- The decoded x86-64 sizing paths return the EthLib-backed reference result. -/
theorem execute_reference (s : Cpu) (live : s.ms = none)
    (branchTarget : canonical (s.rip + 40#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (apart : WordsDisjoint s.regs.rsp s.regs.rsi) :
    let out := execute s
    match SnappyReference.compressSize (countWord s).toNat with
    | .ok size => out.regs.rax = 0#64 ∧
        out.mem = s.mem.writeSize .q s.regs.rsi (BitVec.ofNat 64 size)
    | .error refusal => out.regs.rax.toNat = refusal.status ∧ out.mem = s.mem := by
  obtain ⟨_, _, _, status, memory, _⟩ := execute_result s live branchTarget returnTarget apart
  dsimp only at status memory ⊢
  by_cases tooLarge : 2 ^ 32 ≤ (countWord s).toNat
  · rw [reference_refused tooLarge]
    rw [ite_eq_left tooLarge] at status memory
    exact ⟨congrArg BitVec.toNat status, memory⟩
  · have accepted := Nat.lt_of_not_ge tooLarge
    rw [reference_accepted accepted]
    rw [ite_eq_right tooLarge] at status memory
    refine ⟨status, memory.trans ?_⟩
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (size_fits_u64 accepted)]
    exact machine_size (countWord s) accepted

end Snappy.CompressSize.X86_64
