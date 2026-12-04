import SnappyProofs.CompressBlock.X86_64HashPair
import SnappyProofs.CompressBlock.X86_64TagArithmetic
import SnappyProofs.CompressBlock.X86_64CompareWidth

namespace Snappy.CompressBlock.X86_64

open X86

def refreshWord (s : Cpu) : Val :=
  s.mem.readSize .q (s.regs.r8 + s.regs.r14 - 1)

def refreshWordInstr : Instr :=
  ⟨.mov .q (.reg .rdx) (.mem {base := some .r8, index := some .r14, disp := (-1)}), 5⟩

def refreshWordLoaded (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rdx (refreshWord s), rip := s.rip + 5#64 }

set_option linter.unusedSimpArgs false in
private theorem refreshWord_eval (s : Cpu) (live : s.ms = none) :
    step refreshWordInstr s = refreshWordLoaded s := by
  have minus : s.regs.r8 + s.regs.r14 + 18446744073709551615#64 = s.regs.r8 + s.regs.r14 - 1#64 := by bv_omega
  simp [refreshWordInstr, refreshWordLoaded, refreshWord, step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.readMem,
    Cpu.setRip, Ea.addr, Ea.offset, Scale.toVal, Regs.get, Value.trunc_q, Value.writeView, minus]

theorem load_refresh_word {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 488#64) (live : s.ms = none) :
    let t := refreshWordLoaded s
    ∃ trace, Prefix base s t 1 trace ∧ t.rip = base + 493#64 ∧
      DataTrace (ContainsByte (s.regs.r8 + s.regs.r14 - 1#64) 8) (fun _ => False) trace := by
  let site : Site := ⟨488, [0x4b, 0x8b, 0x54, 0x30, 0xff], refreshWordInstr⟩
  have linked : siteAt site.offset = some site := by decide +kernel
  have ran := prefix_endpoint (s := s) (m := refreshWordLoaded s) (site := site) linked image pc (by decide)
    live live (refreshWord_eval s live) (by intro bad; cases bad)
  refine ⟨_, ran, ?_, ?_⟩
  · change s.rip + 5#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  · apply DataTrace.observation
    apply DataTrace.single
    intro i hi
    simp only [Ea.addr, Ea.offset, Regs.get, Scale.toVal, Bool.false_eq_true, ↓reduceIte]
    change ContainsByte (s.regs.r8 + s.regs.r14 - 1#64) 8
      (s.regs.r8 + s.regs.r14 * 1#64 + (-(1 : Val)) + BitVec.ofNat 64 i)
    rw [BitVec.mul_one, ← BitVec.sub_eq_add_neg]
    exact ⟨i, hi, rfl⟩

def copyLowWord : Instr := ⟨.mov .d (.reg .rax) (.reg .rdx), 2⟩

def lowWordCopied (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rax (Value.trunc .d s.regs.rdx), rip := s.rip + 2#64 }

set_option linter.unusedSimpArgs false in
private theorem copyLowWord_eval (s : Cpu) (live : s.ms = none) :
    step copyLowWord s = lowWordCopied s := by
  simp [copyLowWord, lowWordCopied, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Value.writeView, Value.trunc_trunc]

def refreshHashSites (offset : Nat) : List Site :=
  [⟨offset, [0x89, 0xd0], copyLowWord⟩,
   ⟨offset + 2, [0x69, 0xc0, 0xbd, 0xa7, 0x35, 0x1e], multiplyInstr⟩,
   ⟨offset + 8, [0xd3, 0xe8], shiftInstr⟩]

def refreshHashKnown (offset : Nat) : Prop := offset = 493 ∨ offset = 516 ∨ offset = 549

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem refreshHashSites_exact {offset : Nat} (known : refreshHashKnown offset) :
    ∀ site ∈ refreshHashSites offset, siteAt site.offset = some site := by
  have checked (n : Nat) (all : (refreshHashSites n).all
      (fun site => decide (siteAt site.offset = some site)) = true) :
      ∀ site ∈ refreshHashSites n, siteAt site.offset = some site :=
    fun site h => of_decide_eq_true (List.all_eq_true.mp all site h)
  rcases known with rfl | rfl | rfl
  · exact checked 493 (by decide +kernel)
  · exact checked 516 (by decide +kernel)
  · exact checked 549 (by decide +kernel)

def refreshHashValue (s : Cpu) : Val :=
  (hashWord (BitVec.ofNat 32 s.regs.rdx.toNat) s.regs.rcx.toNat).zeroExtend 64

/-- Each of the three linked refresh hashes consumes the low word of
the same loaded input window, preserving the window register. -/
theorem hash_refresh_word {s : Cpu} {base : Val} {offset : Nat} (known : refreshHashKnown offset)
    (image : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (shift : s.regs.rcx.toNat < 32) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.rip = base + BitVec.ofNat 64 (offset + 10) ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.regs = s.regs.set .rax (refreshHashValue s) ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  let copy : Site := ⟨offset, [0x89, 0xd0], copyLowWord⟩
  let mul : Site := ⟨offset + 2, [0x69, 0xc0, 0xbd, 0xa7, 0x35, 0x1e], multiplyInstr⟩
  let shr : Site := ⟨offset + 8, [0xd3, 0xe8], shiftInstr⟩
  let a := lowWordCopied s
  have link0 : siteAt copy.offset = some copy := refreshHashSites_exact known copy (by simp [refreshHashSites, copy])
  have link1 : siteAt mul.offset = some mul := refreshHashSites_exact known mul (by simp [refreshHashSites, mul])
  have link2 : siteAt shr.offset = some shr := refreshHashSites_exact known shr (by simp [refreshHashSites, shr])
  have room : offset + 8 < 2 ^ 64 := by rcases known with rfl | rfl | rfl <;> decide
  have aPC : a.rip = base + BitVec.ofNat 64 mul.offset := by
    change s.rip + BitVec.ofNat 64 2 = _
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have first := prefix_endpoint (s := s) (m := a) (site := copy) link0 image pc
    (by change offset < 2 ^ 64; omega) live live (copyLowWord_eval s live) (by intro impossible; cases impossible)
  obtain ⟨t, _, hashed, tLive, tMem, tPC, tRegs, hashTrace⟩ := hash_pair_observed mul shr link1 link2 rfl rfl rfl
    (by change offset + 2 < 2 ^ 64; omega) room aPC image live shift
  have same : BitVec.ofNat 32 a.regs.rax.toNat = BitVec.ofNat 32 s.regs.rdx.toNat := by
    change BitVec.ofNat 32 (Value.trunc .d s.regs.rdx).toNat = _
    apply BitVec.eq_of_toNat_eq
    simp [truncateNat, Size.bits]
  refine ⟨t, _, first.append hashed, tPC, tLive, tMem, ?_, ?_⟩
  · rw [tRegs, hashRegisterOutput, same]
    rfl
  · exact (DataTrace.observation (DataTrace.empty _ _)).append hashTrace

end Snappy.CompressBlock.X86_64
