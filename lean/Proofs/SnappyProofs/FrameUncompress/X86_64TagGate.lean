import SnappyProofs.FrameUncompress.X86_64HeaderGate

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

def testWord (reg : GPR) (length : Nat) : Instr := ⟨.bin .test .q (.reg reg) (.reg reg), length⟩

def testedWord (s : Cpu) (reg : GPR) (length : Nat) : Cpu :=
  ((s.undefBit.2).setFlags (Flags.logic .q (s.regs.get reg) s.undefBit.1 s.flags)).setRip (s.rip + BitVec.ofNat 64 length)

theorem testWordStep (s : Cpu) (reg : GPR) (length : Nat) (live : s.ms = none) :
    step (testWord reg length) s = testedWord s reg length := by
  simp [testWord, testedWord, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.undefBit]

theorem testedWordZero (s : Cpu) (reg : GPR) (length : Nat) :
    (testedWord s reg length).flags.zf = decide (s.regs.get reg = 0#64) := by
  simp [testedWord, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q]
  exact Bool.eq_iff_iff.mpr (by simp)

def compareDword (register : GPR) (constant : Val) (length : Nat) : Instr :=
  ⟨.bin .cmp .d (.reg register) (.imm constant), length⟩

def comparedDword (s : Cpu) (register : GPR) (constant : Val) (length : Nat) : Cpu :=
  (s.setFlags (Flags.sub .d (Value.trunc .d (s.regs.get register)) (Value.trunc .d constant) s.flags)).setRip
    (s.rip + BitVec.ofNat 64 length)

set_option linter.unusedSimpArgs false in
theorem compareDwordStep (s : Cpu) (register : GPR) (constant : Val) (length : Nat) (live : s.ms = none) :
    step (compareDword register constant length) s = comparedDword s register constant length := by
  simp [compareDword, comparedDword, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg]

theorem comparedDwordZero (s : Cpu) (register : GPR) (constant : Val) (length : Nat)
    (small : (s.regs.get register).toNat < 2 ^ 32) (constantSmall : constant.toNat < 2 ^ 32) :
    (comparedDword s register constant length).flags.zf = decide (s.regs.get register = constant) := by
  simp only [comparedDword, Cpu.setRip, Cpu.setFlags, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero]
  have left := Snappy.UncompressBlock.X86_64.trunc_small .d (s.regs.get register) small
  have right := Snappy.UncompressBlock.X86_64.trunc_small .d constant constantSmall
  rw [left, right]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  have sub : (Value.trunc .d (s.regs.get register - constant)).toNat =
      ((s.regs.get register).toNat + 2 ^ 32 - constant.toNat) % 2 ^ 32 := by
    rw [Snappy.UncompressBlock.X86_64.trunc_nat, BitVec.toNat_sub]
    change ((2 ^ 64 - constant.toNat + (s.regs.get register).toNat) % 2 ^ 64) % 2 ^ 32 = _
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    omega
  constructor
  · intro h
    have zero : (Value.trunc .d (s.regs.get register - constant)).toNat = 0 := by simp_all
    rw [sub] at zero
    exact BitVec.eq_of_toNat_eq (by omega)
  · intro h
    rw [h]
    simp

set_option maxRecDepth 25000 in
private theorem gateRows :
    CheckedRow 104 (testWord .r15 3) ∧ CheckedRow 107 ⟨.jcc .ne 12, 2⟩ ∧
    CheckedRow 109 (compareDword .rcx 255 6) ∧ CheckedRow 115 ⟨.jcc .ne 391, 6⟩ := by decide +kernel

def firstTagTrace (p : Placement) (used : Nat) : List (List Access) :=
  [fetchEvent p.code 104 3, fetchEvent p.code 107 2] ++
    if used = 0 then [fetchEvent p.code 109 6, fetchEvent p.code 115 6] else []

theorem firstTagReplay {start : Invocation} (entry : Entry start) {s : Cpu} {used : Nat} {tag : UInt8}
    (pc : s.rip = start.place.code + 104#64) (live : s.ms = none) (memory : CellFrame start s.mem)
    (index : s.regs.r15.toNat = used) (value : s.regs.rcx.toNat = tag.toNat) :
    ∃ final, Path start.place.code (firstTagTrace start.place used) s final ∧ final.ms = none ∧
      final.regs = s.regs ∧ final.mem = s.mem ∧
      final.rip = start.place.code + (if used = 0 ∧ tag.toNat ≠ 255 then 512#64 else 121#64) := by
  obtain ⟨r0, r1, r2, r3⟩ := gateRows
  let a := testedWord s .r15 3
  have aPC : a.rip = start.place.code + 107#64 := by
    change s.rip + 3#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  have ran0 := fetchOnlyRow (before := s) (after := a) entry r0 memory pc live live (testWordStep s .r15 3 live) rfl
  change Path start.place.code [fetchEvent start.place.code 104 3] s a at ran0
  have first : Cc.ne.eval a.flags = decide (used ≠ 0) := by
    change Bool.not a.flags.zf = _
    rw [testedWordZero]
    have equal : s.regs.get .r15 = 0#64 ↔ used = 0 :=
      ⟨fun e => by rw [← index]; exact congrArg BitVec.toNat e,
       fun e => BitVec.eq_of_toNat_eq (index.trans e)⟩
    exact Bool.eq_iff_iff.mpr (by simp [equal])
  let b := a.setRip (start.place.code + BitVec.ofNat 64 (if Cc.ne.eval a.flags then 121 else 107 + 2))
  have ran1 := conditionalRow entry r1 aPC live memory
    (show BitVec.ofNat 64 (107 + 2) + 12 = BitVec.ofNat 64 121 by decide +kernel) (by decide : 121 < 567)
  change Path start.place.code _ a b at ran1
  by_cases initial : used = 0
  · have bPC : b.rip = start.place.code + 109#64 := by
      change start.place.code + BitVec.ofNat 64 (if Cc.ne.eval a.flags then 121 else 107 + 2) = _
      rw [first]
      simp [initial]
    let c := comparedDword b .rcx 255 6
    have cPC : c.rip = start.place.code + 115#64 := by
      change b.rip + 6#64 = _
      rw [bPC, BitVec.add_assoc] <;> rfl
    have ran2 := fetchOnlyRow (before := b) (after := c) entry r2 memory bPC live live
      (compareDwordStep b .rcx 255 6 live) rfl
    change Path start.place.code [fetchEvent start.place.code 109 6] b c at ran2
    let d := c.setRip (start.place.code + BitVec.ofNat 64 (if Cc.ne.eval c.flags then 512 else 115 + 6))
    have ran3 := conditionalRow entry r3 cPC live memory
      (show BitVec.ofNat 64 (115 + 6) + 391 = BitVec.ofNat 64 512 by decide +kernel) (by decide : 512 < 567)
    change Path start.place.code _ c d at ran3
    have small : (b.regs.get .rcx).toNat < 2 ^ 32 := by
      change s.regs.rcx.toNat < _
      rw [value]
      have byte : tag.toNat < 256 := tag.toBitVec.isLt
      omega
    have wrong : Cc.ne.eval c.flags = decide (tag.toNat ≠ 255) := by
      change Bool.not c.flags.zf = _
      rw [comparedDwordZero _ _ _ _ small (by decide)]
      have eq : b.regs.get .rcx = 255#64 ↔ tag.toNat = 255 :=
        ⟨fun e => value.symm.trans (congrArg BitVec.toNat e),
         fun e => BitVec.eq_of_toNat_eq (value.trans e)⟩
      change (!decide (b.regs.get .rcx = 255#64)) = _
      exact Bool.eq_iff_iff.mpr (by simp [eq])
    refine ⟨d, ?_, live, rfl, rfl, ?_⟩
    · simpa only [firstTagTrace, initial, ite_true, List.cons_append, List.nil_append] using
        ran0.append (ran1.append (ran2.append ran3))
    · change start.place.code + BitVec.ofNat 64 (if Cc.ne.eval c.flags then 512 else 115 + 6) = _
      rw [wrong]
      by_cases eq : tag.toNat = 255 <;> simp [initial, eq]
  · refine ⟨b, ?_, live, rfl, rfl, ?_⟩
    · simpa only [firstTagTrace, initial, ite_false, List.cons_append, List.nil_append] using ran0.append ran1
    · change start.place.code + BitVec.ofNat 64 (if Cc.ne.eval a.flags then 121 else 107 + 2) = _
      rw [first]
      simp [initial]

end Snappy.FrameUncompress.X86_64
