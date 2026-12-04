import SnappyProofs.CompressBlock.X86_64HashPair
import SnappyProofs.CompressBlock.X86_64TableSetup

namespace Snappy.CompressBlock.X86_64

open X86

private def limitScan (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .r12 (s.regs.r9 - 15#64)
    rip := s.rip + 4#64 }

def clearPendingInstr : Instr := ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩

private def startPosition (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .r14 1
    rip := s.rip + 6#64 }

private def loadFirstWord (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .rax (Value.trunc .d (s.mem.readSize .d (s.regs.r8 + 1#64)))
    rip := s.rip + 4#64 }

def seedHash (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .r15 (Value.trunc .d s.regs.rax)
    rip := s.rip + 3#64 }

set_option linter.unusedSimpArgs false in
private theorem limitScan_eval (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .r12 {base := some .r9, disp := -15}, 4⟩ s = limitScan s := by
  have delta : s.regs.r9 + 18446744073709551601#64 = s.regs.r9 - 15#64 := by bv_omega
  simp [step, Cpu.stopped, live, Op.lockIllegal, Ea.offset, Cpu.setReg, Cpu.setRip, Regs.get,
    Value.writeView, Value.trunc_q, limitScan, delta]

set_option linter.unusedSimpArgs false in
theorem clearPending_effect (s : Cpu) (live : s.ms = none) :
    let t := step clearPendingInstr s
    t.regs = s.regs.set .r13 0 ∧ t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 3#64 := by
  simp [clearPendingInstr, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Regs.get, Regs.set, Value.writeView, Value.trunc]

set_option linter.unusedSimpArgs false in
private theorem startPosition_eval (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .r14) (.imm 1), 6⟩ s = startPosition s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Value.writeView, Value.trunc, Size.mask, startPosition]

set_option linter.unusedSimpArgs false in
private theorem loadFirstWord_eval (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.mem {base := some .r8, disp := 1}), 4⟩ s = loadFirstWord s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.readMem, Regs.get, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc_trunc, loadFirstWord]

set_option linter.unusedSimpArgs false in
theorem seedHash_eval (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .r15) (.reg .rax), 3⟩ s = seedHash s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Value.writeView, Value.trunc_trunc, seedHash]

def searchSeedSaved (r : Regs) : Regs :=
  ((((r.set .rax 0).set .r12 0).set .r13 0).set .r14 0).set .r15 0

private theorem seedHash_saved (s : Cpu) : searchSeedSaved (seedHash s).regs = searchSeedSaved s.regs := rfl

private theorem hashOutput_saved (r : Regs) : searchSeedSaved (hashRegisterOutput r) = searchSeedSaved r := rfl

private theorem firstWord_saved (s : Cpu) : searchSeedSaved (loadFirstWord s).regs = searchSeedSaved s.regs := rfl

private theorem startPosition_saved (s : Cpu) : searchSeedSaved (startPosition s).regs = searchSeedSaved s.regs := rfl

private theorem clearPending_saved (r : Regs) : searchSeedSaved (r.set .r13 0) = searchSeedSaved r := rfl

private theorem limitScan_saved (s : Cpu) : searchSeedSaved (limitScan s).regs = searchSeedSaved s.regs := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- After the exact table clear, the linked instructions establish
the scan end, load the first four-byte sequence, and hash it. -/
theorem start_search {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 93#64) (live : s.ms = none) (shift : s.regs.rcx.toNat < 32) :
    ∃ t trace, Prefix base s t 7 trace ∧ t.rip = base + 121#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.r12 = s.regs.r9 - 15#64 ∧ t.regs.r13 = 0 ∧ t.regs.r14 = 1 ∧
      t.regs.r15 = (hashWord (BitVec.ofNat 32 (s.mem.readSize .d (s.regs.r8 + 1#64)).toNat)
        s.regs.rcx.toNat).zeroExtend 64 ∧
      searchSeedSaved t.regs = searchSeedSaved s.regs ∧
      DataTrace (ContainsByte (s.regs.r8 + 1#64) 4) (fun _ => False) trace := by
  let site0 : Site := ⟨93, [0x4d, 0x8d, 0x61, 0xf1], ⟨.lea .q .r12 {base := some .r9, disp := -15}, 4⟩⟩
  let site1 : Site := ⟨97, [0x45, 0x31, 0xed], clearPendingInstr⟩
  let site2 : Site := ⟨100, [0x41, 0xbe, 1, 0, 0, 0], ⟨.mov .d (.reg .r14) (.imm 1), 6⟩⟩
  let site3 : Site := ⟨106, [0x41, 0x8b, 0x40, 1], ⟨.mov .d (.reg .rax) (.mem {base := some .r8, disp := 1}), 4⟩⟩
  let site4 : Site := ⟨118, [0x41, 0x89, 0xc7], ⟨.mov .d (.reg .r15) (.reg .rax), 3⟩⟩
  let a := limitScan s
  let b := step clearPendingInstr a
  let c := startPosition b
  let d := loadFirstWord c
  have i0 : siteAt site0.offset = some site0 := by decide +kernel
  have i1 : siteAt site1.offset = some site1 := by decide +kernel
  have i2 : siteAt site2.offset = some site2 := by decide +kernel
  have i3 : siteAt site3.offset = some site3 := by decide +kernel
  have i4 : siteAt site4.offset = some site4 := by decide +kernel
  obtain ⟨bReg, bMem, bLive, bPC⟩ := clearPending_effect a live
  have aPC : a.rip = base + 97#64 := by change s.rip + 4#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have bAt : b.rip = base + 100#64 := by rw [bPC, aPC, BitVec.add_assoc]; rfl
  have cAt : c.rip = base + 106#64 := by change b.rip + 6#64 = _; rw [bAt, BitVec.add_assoc]; rfl
  have dAt : d.rip = base + 110#64 := by change c.rip + 4#64 = _; rw [cAt, BitVec.add_assoc]; rfl
  have kept : ImageLoaded base b.mem := by rw [bMem]; exact image
  have count : d.regs.rcx.toNat < 32 := by
    change b.regs.rcx.toNat < 32
    rw [bReg]
    exact shift
  obtain ⟨hashed, _, hash, hashLive, hashMem, hashPC, hashRegs, hashTrace⟩ :=
    first_hash_pair_observed (s := d) kept bLive dAt count
  let t := seedHash hashed
  have p0 := prefix_endpoint (s := s) (m := a) (site := site0) i0 image pc (by decide)
    live live (limitScan_eval s live) (by intro stopped; cases stopped)
  have p1 := prefix_endpoint (s := a) (m := b) (site := site1) i1 image aPC (by decide)
    live bLive rfl (by intro stopped; cases stopped)
  have p2 := prefix_endpoint (s := b) (m := c) (site := site2) i2 kept bAt (by decide)
    bLive bLive (startPosition_eval b bLive) (by intro stopped; cases stopped)
  have p3 := prefix_endpoint (s := c) (m := d) (site := site3) i3 kept cAt (by decide)
    bLive bLive (loadFirstWord_eval c bLive) (by intro stopped; cases stopped)
  have hashImage : ImageLoaded base hashed.mem := by rwa [hashMem]
  have p4 := prefix_endpoint (s := hashed) (m := t) (site := site4) i4 hashImage hashPC (by decide)
    hashLive hashLive (seedHash_eval hashed hashLive) (by intro stopped; cases stopped)
  refine ⟨t, _, ((p0.append (p1.append (p2.append p3))).append hash).append p4, ?_,
    hashLive, hashMem.trans bMem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change hashed.rip + 3#64 = _
    rw [hashPC, BitVec.add_assoc]
    rfl
  · change hashed.regs.r12 = _
    rw [hashRegs, hashRegisterOutput]
    change b.regs.r12 = _
    rw [bReg]
    rfl
  · change hashed.regs.r13 = _
    rw [hashRegs, hashRegisterOutput]
    change b.regs.r13 = _
    rw [bReg]
    rfl
  · change hashed.regs.r14 = _
    rw [hashRegs, hashRegisterOutput]
    rfl
  · change Value.trunc .d hashed.regs.rax = _
    rw [hashRegs, hashRegisterOutput]
    change Value.trunc .d ((hashWord (BitVec.ofNat 32 d.regs.rax.toNat) d.regs.rcx.toNat).zeroExtend 64) = _
    have castSmall (n : BitVec 32) : Value.trunc .d (n.zeroExtend 64) = n.zeroExtend 64 := by
      apply BitVec.eq_of_toNat_eq
      rw [Value.trunc, BitVec.toNat_and, show Size.d.mask.toNat = 2 ^ 32 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
      exact Nat.mod_eq_of_lt n.isLt
    rw [castSmall]
    have rcx : d.regs.rcx = s.regs.rcx := by change b.regs.rcx = _; rw [bReg]; rfl
    have first : d.regs.rax = Value.trunc .d (s.mem.readSize .d (s.regs.r8 + 1#64)) := by
      change Value.trunc .d (b.mem.readSize .d (b.regs.r8 + 1#64)) = _
      rw [bMem, bReg]
      rfl
    rw [rcx, first]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [Value.trunc, BitVec.toNat_and, show Size.d.mask.toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_mod]
  · have afterHash : searchSeedSaved hashed.regs = searchSeedSaved d.regs :=
      (congrArg searchSeedSaved hashRegs).trans (hashOutput_saved d.regs)
    have afterClear : searchSeedSaved b.regs = searchSeedSaved a.regs :=
      (congrArg searchSeedSaved bReg).trans (clearPending_saved a.regs)
    exact (seedHash_saved hashed).trans (afterHash.trans ((firstWord_saved c).trans
      ((startPosition_saved b).trans (afterClear.trans (limitScan_saved s)))))
  · have seedRead : DataTrace (ContainsByte (s.regs.r8 + 1#64) 4) (fun _ => False) (site3.observation c d) := by
      apply DataTrace.observation
      apply DataTrace.single
      intro i hi
      simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
      change ContainsByte (s.regs.r8 + 1#64) 4 (b.regs.r8 + 0#64 + 1#64 + BitVec.ofNat 64 i)
      rw [bReg, BitVec.add_zero]
      exact ⟨i, hi, rfl⟩
    exact (((DataTrace.observation (DataTrace.empty _ _)).append
      ((DataTrace.observation (DataTrace.empty _ _)).append
        ((DataTrace.observation (DataTrace.empty _ _)).append seedRead))).append
          (hashTrace.weaken (fun _ bad => bad.elim) (fun _ bad => bad))).append
            (DataTrace.observation (DataTrace.empty _ _))

end Snappy.CompressBlock.X86_64
