import SnappyProofs.UncompressBlock.RISCV64WideStart

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterBranch afterBranchView)

def wideByteSchedule (place : Placement) (consumed : Nat) : List Event :=
  [scheduled place.code 64 [⟨.read, addressAt place.source.base consumed, 1⟩],
    scheduled place.code 68, scheduled place.code 70, scheduled place.code 74,
    scheduled place.code 78, scheduled place.code 80, scheduled place.code 82]

set_option maxHeartbeats 2000000 in
theorem replay_wide_step {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 64)
    (available : consumed < call.place.source.size) :
    ∃ next trace, trace.length = 7 ∧ trace = wideByteSchedule call.place consumed ∧ ScopedPath call.place trace current.machine next.machine ∧
      Position call next (consumed + 1) produced ∧
      next.registers.pc = addressAt call.place.code (if current.registers.reg 7 = 1#64 then 86 else 64) ∧
      next.registers.reg 6 = current.registers.reg 6 |||
        ((call.place.input[consumed]'(by rw [entry.inputSize]; exact available)).toBitVec.zeroExtend 64 <<<
          ((current.registers.reg 29).setWidth 6).toNat) ∧
      next.registers.reg 29 = current.registers.reg 29 + 8 ∧
      next.registers.reg 7 = current.registers.reg 7 - 1 := by
  let byte := call.place.input[consumed]'(by rw [entry.inputSize]; exact available)
  have reads : PermittedRead call.place (current.registers.reg 12 + (0 : BitVec 12).signExtend 64) 1 := by
    change PermittedRead call.place (current.registers.reg 12 + 0#64) 1
    rw [BitVec.add_zero]
    exact p.source_readable entry available
  have fetched := replay_load .byte 12 28 0 (offset := 64) ⟨rfl, rfl, rfl, rfl⟩ entry p.machine pc
    (.inl ⟨rfl, rfl⟩) reads (.inl rfl) rfl
  have loadedWord : Width.byte.load current.memory (current.registers.reg 12 + (0 : BitVec 12).signExtend 64) =
      byte.toBitVec.zeroExtend 64 := by
    change (current.memory.read8 (current.registers.reg 12 + 0#64)).zeroExtend 64 = _
    rw [BitVec.add_zero, p.input_byte entry available]
  dsimp only at fetched
  rw [loadedWord] at fetched
  let read := writeView current 4 28 (byte.toBitVec.zeroExtend 64)
  have pc68 : read.registers.pc = addressAt call.place.code 68 := by
    rw [writeView_pc, pc]
    exact address_add _ 64 4
  let incremented := writeView read 2 12 (read.registers.reg 12 + 1)
  have cursor := replay_addi_compressed 12 1 (offset := 68) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := read) fetched.2 pc68
  have pc70 : incremented.registers.pc = addressAt call.place.code 70 := by
    rw [writeView_pc, pc68]
    exact address_add _ 68 2
  let shifted := writeView incremented 4 28
    (incremented.registers.reg 28 <<< ((incremented.registers.reg 29).setWidth 6).toNat)
  have shift := replay_binary 28 28 29 .SLL (offset := 70) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := incremented) cursor.2 pc70
  have pc74 : shifted.registers.pc = addressAt call.place.code 74 := by
    rw [writeView_pc, pc70]
    exact address_add _ 70 4
  let packed := writeView shifted 4 6 (shifted.registers.reg 6 ||| shifted.registers.reg 28)
  have pack := replay_binary 6 6 28 .OR (offset := 74) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := shifted) shift.2 pc74
  have pc78 : packed.registers.pc = addressAt call.place.code 78 := by
    rw [writeView_pc, pc74]
    exact address_add _ 74 4
  let advanced := writeView packed 2 29 (packed.registers.reg 29 + 8)
  have advance := replay_addi_compressed 29 8 (offset := 78) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := packed) pack.2 pc78
  have pc80 : advanced.registers.pc = addressAt call.place.code 80 := by
    rw [writeView_pc, pc78]
    exact address_add _ 78 2
  let counted := writeView advanced 2 7 (advanced.registers.reg 7 - 1)
  have count := replay_addi_compressed 7 (-1) (offset := 80) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := advanced) advance.2 pc80
  have sub (value : Addr) : value + ((-1 : BitVec 6).signExtend 12).signExtend 64 = value - 1 := by
    change value + 18446744073709551615#64 = value - 1
    bv_omega
  dsimp only at count
  rw [sub] at count
  have pc82 : counted.registers.pc = addressAt call.place.code 82 := by
    rw [writeView_pc, pc80]
    exact address_add _ 80 2
  have target : counted.registers.pc + (-18 : BitVec 13).signExtend 64 = addressAt call.place.code 64 := by
    rw [pc82, addressAt, BitVec.add_assoc]
    rfl
  let again := branchTaken .BNE (counted.registers.reg 7) (counted.registers.reg 0)
  let final : View := ⟨afterBranch counted.machine counted.registers again (-18),
    afterBranchView counted.registers again (-18), counted.memory⟩
  have branch := replay_branch 7 0 (-18) .BNE (offset := 82) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := counted) count.2 pc82 (evenAt entry target (by decide))
  have scratch (r : Reg) (a : r ≠ 7) (b : r ≠ 29) (c : r ≠ 6) (d : r ≠ 28) (e : r ≠ 12) :
      final.registers.reg r = current.registers.reg r := by
    change counted.registers.reg r = _
    rw [writeView_other _ _ _ _ _ a, writeView_other _ _ _ _ _ b, writeView_other _ _ _ _ _ c,
      writeView_other _ _ _ _ _ d, writeView_other _ _ _ _ _ e, writeView_other _ _ _ _ _ d]
  have counter : final.registers.reg 7 = current.registers.reg 7 - 1 := by
    change counted.registers.reg 7 = _
    rw [writeView_dest _ _ _ _ (by decide)]
    rw [writeView_other _ _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide),
      writeView_other _ _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide),
      writeView_other _ _ _ _ _ (by decide)]
  have shiftedAmount : incremented.registers.reg 29 = current.registers.reg 29 := by
    rw [writeView_other _ _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide)]
  have keepOutput (r : Reg) (keep : r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ PreservedRegister r) :
      final.registers.reg r = current.registers.reg r := by
    have avoid (n : Reg) (different : ¬(n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ PreservedRegister n)) :
        r ≠ n := by
      intro same
      subst r
      exact different keep
    exact scratch r (avoid 7 (by decide)) (avoid 29 (by decide)) (avoid 6 (by decide))
      (avoid 28 (by decide)) (avoid 12 (by decide))
  refine ⟨final, _, rfl, ?_,
    (((((fetched.1.append cursor.1).append shift.1).append pack.1).append advance.1).append count.1).append branch.1,
    ⟨branch.2, by omega, p.outputBound, ?_, (keepOutput 13 (by simp)).trans p.inputEnd,
      (keepOutput 14 (by simp)).trans p.outputBase, (keepOutput 15 (by simp)).trans p.outputEnd,
      (keepOutput 16 (by simp)).trans p.output, p.initialized, ?_⟩,
    ?_, ?_, ?_, counter⟩
  · have first : observed current.registers (exactSite 64) =
        scheduled call.place.code 64 [⟨.read, addressAt call.place.source.base consumed, 1⟩] := by
      apply scheduled_at pc
      change ([⟨.read, current.registers.reg 12 + 0#64, 1⟩] : Event) = _
      rw [BitVec.add_zero, p.source]
    rw [first, scheduled_at (data := []) pc68 rfl]
    -- Fold the exact scalar register adapters back into the intermediate views before rewriting.
    change ([scheduled _ 64 _, scheduled _ 68, observed incremented.registers (exactSite 70),
      observed shifted.registers (exactSite 74), observed packed.registers (exactSite 78),
      observed advanced.registers (exactSite 80), observed counted.registers (exactSite 82)] : List Event) = _
    rw [scheduled_at (data := []) pc70 rfl, scheduled_at (data := []) pc74 rfl,
      scheduled_at (data := []) pc78 rfl, scheduled_at (data := []) pc80 rfl, scheduled_at (data := []) pc82 rfl]
    rfl
  · change counted.registers.reg 12 = _
    rw [writeView_other _ _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide),
      writeView_other _ _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide),
      writeView_dest _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide)]
    change current.registers.reg 12 + 1#64 = _
    rw [p.source]
    exact address_add _ consumed 1
  · intro r saved
    exact (keepOutput r (by simp [saved])).trans (p.abi r saved)
  · change (if again then counted.registers.pc + (-18 : BitVec 64) else counted.registers.pc + 4#64) = _
    have tested : again = decide (current.registers.reg 7 ≠ 1#64) := by
      unfold again branchTaken
      change (!(counted.registers.reg 7 == 0#64)) = _
      change counted.registers.reg 7 = _ at counter
      rw [counter]
      change Bool.not (current.registers.reg 7 - 1#64 == 0#64) = _
      by_cases zero : current.registers.reg 7 = 1#64
      · have eq : current.registers.reg 7 - 1#64 = 0#64 := by bv_omega
        rw [eq, decide_eq_false (fun ne => ne zero)]
        rfl
      · have ne : current.registers.reg 7 - 1#64 ≠ 0#64 := by bv_omega
        have comparison : (current.registers.reg 7 - 1#64 == 0#64) = false := by
          cases h : (current.registers.reg 7 - 1#64 == 0#64)
          · rfl
          · exact False.elim (ne (beq_iff_eq.mp h))
        rw [comparison, decide_eq_true zero]
        rfl
    rw [tested]
    by_cases done : current.registers.reg 7 = 1#64
    · have none : decide (current.registers.reg 7 ≠ 1#64) = false := decide_eq_false (fun ne => ne done)
      rw [none, ite_eq_left done, pc82]
      exact address_add _ 82 4
    · have more : decide (current.registers.reg 7 ≠ 1#64) = true := decide_eq_true done
      rw [more, ite_eq_right done]
      exact target
  · change counted.registers.reg 6 = _
    rw [writeView_other _ _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide),
      writeView_dest _ _ _ _ (by decide)]
    have old : shifted.registers.reg 6 = current.registers.reg 6 := by
      rw [writeView_other _ _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide),
        writeView_other _ _ _ _ _ (by decide)]
    rw [old, writeView_dest _ _ _ _ (by decide), shiftedAmount,
      writeView_other _ _ _ _ _ (by decide), writeView_dest _ _ _ _ (by decide)]
  · change counted.registers.reg 29 = _
    rw [writeView_other _ _ _ _ _ (by decide), writeView_dest _ _ _ _ (by decide),
      writeView_other _ _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide), shiftedAmount]

end Snappy.UncompressBlock.RISCV64
