import SnappyProofs.FrameUncompress.X86_64TagGate

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.UncompressBlock.X86_64 (trunc_small trunc_nat)

private def reservedIndex : Instr := ⟨.lea .d .rdx (direct .rcx (-2#64)), 3⟩

set_option maxRecDepth 25000 in
private theorem reservedRows :
    CheckedRow 121 reservedIndex ∧ CheckedRow 124 (compareDword .rdx 125 3) ∧
    CheckedRow 127 ⟨.jcc .be 386, 6⟩ := by decide +kernel

private theorem reservedIndexStep (s : Cpu) (live : s.ms = none) :
    step reservedIndex s = move s 3 .d .rdx (s.regs.rcx - 2#64) := by
  simp [reservedIndex, move, step, Cpu.stopped, live, direct, Ea.offset, Regs.get, BitVec.sub_eq_add_neg]

private theorem reservedValue (word : Val) (small : word.toNat < 256) :
    (Value.trunc .d (word - 2#64)).toNat ≤ 125 ↔ 2 ≤ word.toNat ∧ word.toNat < 128 := by
  rw [trunc_nat, BitVec.toNat_sub]
  change ((2 ^ 64 - 2 + word.toNat) % 2 ^ 64) % 2 ^ 32 ≤ 125 ↔ _
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
  omega

theorem comparedDwordBelow (s : Cpu) (r : GPR) (n : Val) (length : Nat)
    (fits : (s.regs.get r).toNat < 2 ^ 32) (constant : n.toNat < 2 ^ 32) :
    Cc.be.eval (comparedDword s r n length).flags = decide ((s.regs.get r).toNat ≤ n.toNat) := by
  have z := comparedDwordZero s r n length fits constant
  have c : (comparedDword s r n length).flags.cf = decide ((s.regs.get r).toNat < n.toNat) := by
    change (Flags.sub .d (Value.trunc .d (s.regs.get r)) (Value.trunc .d n) s.flags).cf = _
    simp only [Flags.sub, Flags.subCF, Value.uval, trunc_small .d _ fits, trunc_small .d _ constant]
  have eq : s.regs.get r = n ↔ (s.regs.get r).toNat = n.toNat :=
    ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  simp only [Cc.eval, z, c]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, eq]
  omega

def reservedEvents (p : Placement) : List (List Access) :=
  [fetchEvent p.code 121 3, fetchEvent p.code 124 3, fetchEvent p.code 127 6]

set_option maxRecDepth 25000 in
theorem reservedReplay {start : Invocation} (entry : Entry start) {s : Cpu} {tag : UInt8}
    (pc : s.rip = start.place.code + 121#64) (live : s.ms = none) (memory : CellFrame start s.mem)
    (type : s.regs.rcx.toNat = tag.toNat) :
    ∃ final, Path start.place.code (reservedEvents start.place) s final ∧ final.ms = none ∧ final.mem = s.mem ∧
      final.rip = start.place.code + (if 2 ≤ tag.toNat ∧ tag.toNat < 128 then 519#64 else 133#64) ∧
      ∀ r : GPR, r ≠ .rdx → final.regs.get r = s.regs.get r := by
  obtain ⟨r0, r1, r2⟩ := reservedRows
  let a := move s 3 .d .rdx (s.regs.rcx - 2#64)
  let b := comparedDword a .rdx 125 3
  let final := b.setRip (start.place.code + BitVec.ofNat 64 (if Cc.be.eval b.flags then 519 else 127 + 6))
  have aPC : a.rip = start.place.code + 124#64 := by
    change s.rip + 3#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  have bPC : b.rip = start.place.code + 127#64 := by
    change a.rip + 3#64 = _
    rw [aPC, BitVec.add_assoc] <;> rfl
  have p0 := fetchOnlyRow (before := s) (after := a) entry r0 memory pc live live (reservedIndexStep s live) rfl
  have p1 := fetchOnlyRow (before := a) (after := b) entry r1 memory aPC live live (compareDwordStep a .rdx 125 3 live) rfl
  have p2 := conditionalRow entry r2 bPC live memory
    (show BitVec.ofNat 64 (127 + 6) + 386 = BitVec.ofNat 64 519 by decide +kernel) (by decide : 519 < 567)
  change Path start.place.code [fetchEvent start.place.code 127 6] b final at p2
  change Path start.place.code [fetchEvent start.place.code 121 3] s a at p0
  change Path start.place.code [fetchEvent start.place.code 124 3] a b at p1
  have computed : a.regs.rdx = Value.trunc .d (s.regs.rcx - 2#64) := rfl
  have small : (a.regs.get .rdx).toNat < 2 ^ 32 := by
    change a.regs.rdx.toNat < _
    rw [computed, trunc_nat]
    exact Nat.mod_lt _ (by decide)
  have tagByte : s.regs.rcx.toNat < 256 := by rw [type]; exact tag.toBitVec.isLt
  have checked : Cc.be.eval b.flags = decide (2 ≤ tag.toNat ∧ tag.toNat < 128) := by
    change Cc.be.eval (comparedDword a .rdx 125 3).flags = _
    rw [comparedDwordBelow a .rdx 125 3 small (by decide)]
    change decide (a.regs.rdx.toNat ≤ 125) = _
    rw [computed]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [reservedValue _ tagByte, type]
  refine ⟨final, p0.append (p1.append p2), live, rfl, ?_, ?_⟩
  · change start.place.code + BitVec.ofNat 64 (if Cc.be.eval b.flags then 519 else 127 + 6) = _
    rw [checked]
    by_cases isReserved : 2 ≤ tag.toNat ∧ tag.toNat < 128 <;> simp [isReserved]
  · intro r keep
    cases r <;> first | contradiction | rfl

end Snappy.FrameUncompress.X86_64
