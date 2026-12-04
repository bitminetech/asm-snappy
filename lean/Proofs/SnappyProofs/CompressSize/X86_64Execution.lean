import X86.Semantics
import Init.Data.BitVec.Bitblast

namespace Snappy.CompressSize.X86_64

open X86

private theorem trunc64 (v : Val) : Value.trunc .q v = v := by
  change v &&& BitVec.allOnes 64 = v
  exact BitVec.and_allOnes


def divSixShiftAdd (count : BitVec 64) : BitVec 64 :=
  let pair := count + (count <<< 2)
  let byte := pair + (pair <<< 4)
  let half := byte + (byte <<< 8)
  let word := half + (half <<< 16)
  (count + (word <<< 1)) >>> 34

private theorem reciprocal_floor (n : Nat) (bound : n < 2 ^ 32) :
    n * 2863311531 / 2 ^ 34 = n / 6 := by
  omega

theorem divSixShiftAdd_correct (count : BitVec 64) (bound : count.toNat < 2 ^ 32) :
    divSixShiftAdd count = count / 6 := by
  have pair : (count + (count <<< 2)).toNat = count.toNat * 5 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft]
    simp only [Nat.shiftLeft_eq, Nat.reducePow, Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  let pairVal := count + (count <<< 2)
  let byteVal := pairVal + (pairVal <<< 4)
  have byte : byteVal.toNat = count.toNat * 85 := by
    change (pairVal + (pairVal <<< 4)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft]
    change (pairVal.toNat + (pairVal.toNat <<< 4) % 2 ^ 64) % 2 ^ 64 = _
    have pairNat : pairVal.toNat = count.toNat * 5 := pair
    rw [pairNat]
    simp only [Nat.shiftLeft_eq, Nat.reducePow, Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  let halfVal := byteVal + (byteVal <<< 8)
  have half : halfVal.toNat = count.toNat * 21845 := by
    change (byteVal + (byteVal <<< 8)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, byte]
    simp only [Nat.shiftLeft_eq, Nat.reducePow, Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  let wordVal := halfVal + (halfVal <<< 16)
  have word : wordVal.toNat = count.toNat * 1431655765 := by
    change (halfVal + (halfVal <<< 16)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, half]
    simp only [Nat.shiftLeft_eq, Nat.reducePow, Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have product : (count + (wordVal <<< 1)).toNat = count.toNat * 2863311531 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, word]
    simp only [Nat.shiftLeft_eq, Nat.reducePow, Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  apply BitVec.eq_of_toNat_eq
  change ((count + (wordVal <<< 1)) >>> 34).toNat = (count / 6).toNat
  rw [BitVec.toNat_ushiftRight, product, BitVec.toNat_udiv]
  rw [Nat.shiftRight_eq_div_pow]
  exact reciprocal_floor count.toNat bound

private def memArg (base : GPR) (disp : Val) : Operand :=
  .mem { base := some base, disp }

def countWord (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 16#64)
private def loadCount : Instr := ⟨.mov .q (.reg .rax) (memArg .rdi 16), 4⟩
private def loadLimit : Instr := ⟨.mov .d (.reg .rcx) (.imm 0xffffffff), 5⟩
private def compareLimit : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
private def refuseLarge : Instr := ⟨.jcc .a 58, 2⟩
private def saveCount : Instr := ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
private def pairLEA : Instr :=
  ⟨.lea .q .rax { base := some .rax, index := some .rax, scale := .s4 }, 4⟩
private def copyFactor : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
private def shiftFactor (bits : BitVec 8) : Instr :=
  ⟨.shift .shl .q (.reg .rcx) (.imm8 bits), 4⟩
private def addFactor : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩
private def productLEA : Instr :=
  ⟨.lea .q .rax { base := some .r8, index := some .rax, scale := .s2 }, 4⟩
private def shiftQuotient : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 34), 4⟩

private def stretch (bits : BitVec 8) (s : Cpu) : Cpu :=
  step addFactor (step (shiftFactor bits) (step copyFactor s))

private def divide (s : Cpu) : Cpu :=
  step shiftQuotient (step productLEA
    (stretch 16 (stretch 8 (stretch 4 (step pairLEA (step saveCount s))))))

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
    let calculated := step addOverhead (step addCount (divide branched))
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
    (target : canonical (s.rip + 72#64) = true) :
    step refuseLarge (step compareLimit (step loadLimit (step loadCount s))) =
      { s with
        regs := { s.regs with rax := countWord s, rcx := 0xffffffff#64 }
        rip := if 2 ^ 32 ≤ (countWord s).toNat then s.rip + 72#64 else s.rip + 14#64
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
inputs, with full memory effect and the integer nonvolatile register frame.
Instruction fetching and native adapter obligations are separate. -/
theorem execute_result (s : Cpu) (live : s.ms = none)
    (branchTarget : canonical (s.rip + 72#64) = true)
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
  have different : s.rip + 72#64 ≠ s.rip + 14#64 := by
    intro e
    have sub := congrArg (fun addr => addr - s.rip) e
    exact (by decide : 72#64 ≠ 14#64)
      (by simpa only [BitVec.add_comm s.rip, BitVec.add_sub_cancel] using sub)
  by_cases large : 2 ^ 32 ≤ (countWord s).toNat
  · dsimp only [execute]
    rw [branch, ite_eq_left large]
    dsimp only
    rw [ite_eq_right different]
    let branched := { s with
      regs := { s.regs with rax := countWord s, rcx := 0xffffffff#64 }
      rip := s.rip + 72#64
      flags := Flags.sub .q (countWord s) 0xffffffff#64 s.flags }
    let refused := { branched with
      regs := { branched.regs with rax := 3#64 }
      rip := s.rip + 77#64 }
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
    let value := countWord s / 6#64 + countWord s + 56#64
    let status := step successStatus (step storeSize (step addOverhead (step addCount
      (divide branched))))
    have fit : (countWord s).toNat < 2 ^ 32 := by omega
    have computed := divSixShiftAdd_correct (countWord s) fit
    have timesTwo (x : Val) : x * 2#64 = x <<< 1 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have timesFour (x : Val) : x * 4#64 = x <<< 2 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have result : status.ms = none ∧ status.regs.rax = 0#64 ∧
        status.regs.rsp = s.regs.rsp ∧ status.regs.rbx = s.regs.rbx ∧
        status.regs.rbp = s.regs.rbp ∧ status.regs.r12 = s.regs.r12 ∧
        status.regs.r13 = s.regs.r13 ∧ status.regs.r14 = s.regs.r14 ∧
        status.regs.r15 = s.regs.r15 ∧ status.mem = s.mem.writeSize .q s.regs.rsi value ∧
        status.xmm = s.xmm := by
      have zero : Value.trunc .d 0#64 = 0#64 := by decide +kernel
      simp [status, divide, stretch, branched, saveCount, pairLEA, copyFactor, shiftFactor,
        addFactor, productLEA, shiftQuotient, addCount, addOverhead, storeSize, successStatus,
        step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
        Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Cpu.writeMem, Value.writeView,
        Flags.addResult, Flags.shiftCount, Regs.get, Regs.set, memArg, Ea.addr, Ea.offset,
        Scale.toVal, timesTwo, timesFour, zero, value, BitVec.add_assoc]
      have write := congrArg
        (fun quotient => s.mem.writeSize .q s.regs.rsi (quotient + (countWord s + 56#64)))
        computed
      simpa [divSixShiftAdd, BitVec.add_assoc] using write
    obtain ⟨ok, code, rsp, rbx, rbp, r12, r13, r14, r15, memory, xmm⟩ := result
    have retWord : status.mem.readSize .q status.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      rw [rsp, memory]
      exact returnWord_after_store s value apart
    have returns : canonical (status.mem.readSize .q status.regs.rsp) = true :=
      retWord.symm ▸ returnTarget
    change let out := step ret status; _
    dsimp only
    rw [execute_ret status ok returns, retWord, ite_eq_right large, ite_eq_right large]
    exact ⟨ok, rfl, congrArg (fun word => word + 8#64) rsp, code, memory,
      rbx, rbp, r12, r13, r14, r15, xmm⟩

end Snappy.CompressSize.X86_64
