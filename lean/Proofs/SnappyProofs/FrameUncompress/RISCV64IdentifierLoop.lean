import SnappyProofs.FrameUncompress.RISCV64IdentifierByte

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

def identifierMatch (p : Placement) (payload i : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => (p.bytes[payload + i]! == identifierByte i) && identifierMatch p payload (i + 1) n

def identifierTrace (p : Placement) (payload i : Nat) : Nat → List Event
  | 0 => []
  | n + 1 => identifierEvents p payload i ++
      if p.bytes[payload + i]! = identifierByte i then identifierTrace p payload (i + 1) n else []

theorem identifierLoop {start : Invocation} (entry : Entry start) (before : Cursor start)
    {payload i n : Nat} (ends : i + n = 6) (fits : payload + 6 ≤ start.place.bytes.size)
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 (identifierOffset i))
    (pointer : before.cpu.reg 7 = start.place.data + BitVec.ofNat 64 payload) :
    ∃ after : Cursor start, Path start.place.code (identifierTrace start.place payload i n) before.machine after.machine ∧
      after.cpu.pc = start.place.code + BitVec.ofNat 64
        (if identifierMatch start.place payload i n then 422 else 454) ∧
      (∀ r : Reg, r ≠ 5 → r ≠ 6 → after.cpu.reg r = before.cpu.reg r) ∧
      after.memory = before.memory := by
  induction n generalizing i before with
  | zero =>
    have : i = 6 := by omega
    subst i
    exact ⟨before, .done _, pc, fun _ _ _ => rfl, rfl⟩
  | succ n ih =>
    have valid : payload + i < start.place.bytes.size := by omega
    let byte : Fin 6 := ⟨i, by omega⟩
    obtain ⟨middle, part, mpc, mRegs, mMemory⟩ := compareIdentifierByte entry before byte payload valid pc pointer
    change middle.cpu.pc = start.place.code + BitVec.ofNat 64
      (if start.place.bytes[payload + i]'valid = identifierByte i then identifierOffset (i + 1) else 454) at mpc
    have get : start.place.bytes[payload + i]! = start.place.bytes[payload + i]'valid := by
      exact getElem!_pos start.place.bytes (payload + i) valid
    by_cases equal : start.place.bytes[payload + i]'valid = identifierByte i
    · have mNext : middle.cpu.pc = start.place.code + BitVec.ofNat 64 (identifierOffset (i + 1)) := by
        rwa [ite_eq_left equal] at mpc
      obtain ⟨after, tail, donePC, doneRegs, doneMem⟩ := ih middle (i := i + 1) (by omega) mNext
        ((mRegs 7 (by decide) (by decide)).trans pointer)
      have matchHead : (start.place.bytes[payload + i]! == identifierByte i) = true := by
        rw [get, equal]
        exact beq_self_eq_true _
      refine ⟨after, ?_, ?_, fun r h5 h6 => (doneRegs r h5 h6).trans (mRegs r h5 h6), doneMem.trans mMemory⟩
      · simpa only [identifierTrace, get, ite_eq_left equal] using part.append tail
      · simpa only [identifierMatch, matchHead, Bool.true_and] using donePC
    · have miss : (start.place.bytes[payload + i]! == identifierByte i) = false := by
        rw [get]
        exact beq_eq_false_iff_ne.mpr equal
      refine ⟨middle, ?_, ?_, mRegs, mMemory⟩
      · simpa only [identifierTrace, get, ite_eq_right equal, List.append_nil] using part
      · simpa only [identifierMatch, miss, Bool.false_and, ite_eq_right equal, Bool.false_eq_true, ↓reduceIte] using mpc

end Snappy.FrameUncompress.RISCV64
