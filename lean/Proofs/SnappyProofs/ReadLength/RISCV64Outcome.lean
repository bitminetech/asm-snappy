import SnappyProofs.ReadLength.RISCV64Expected

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar

private theorem perm_write8 (m : Memory) (a p : Addr) (value : BitVec 8) :
    (m.write8 a value).perm p = m.perm p := by
  by_cases eq : p = a
  · subst p
    cases stored : m.cells a with
    | none => simp [Arm64.Memory.write8, Arm64.Memory.perm, Arm64.Memory.rawPerm, stored]
    | some pair =>
      obtain ⟨p, b⟩ := pair
      cases p <;> simp [Arm64.Memory.write8, Arm64.Memory.perm, Arm64.Memory.rawPerm, Arm64.Perm.rwx, stored]
  · simp [Arm64.Memory.write8, Arm64.Memory.perm, eq]

private theorem perm_write64 (m : Memory) (a p : Addr) (value : Addr) :
    (m.write64 a value).perm p = m.perm p := by
  simp only [Arm64.Memory.write64, perm_write8]

private theorem allPerm_at {m : Memory} {test : Option Arm64.Perm → Bool} {p : Addr} {length : Nat}
    (valid : m.allPerm test p length = true) {i : Nat} (inside : i < length) :
    test (m.perm (p + BitVec.ofNat 64 i)) = true := by
  induction length generalizing i p with
  | zero => omega
  | succ n ih =>
    simp only [Arm64.Memory.allPerm, Bool.and_eq_true] at valid
    cases i with
    | zero => simpa using valid.1
    | succ i =>
      have held := ih valid.2 (i := i) (by omega)
      simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using held

private theorem outputMapped {s : CallState} (entry : Entry s) {i : Nat} (inside : i < 16) :
    (s.memory.perm (s.call.output.base + BitVec.ofNat 64 i)).isSome = true := by
  have flags := allPerm_at entry.outputGrant inside
  cases p : s.memory.perm (s.call.output.base + BitVec.ofNat 64 i) with
  | none =>
    rw [p] at flags
    contradiction
  | some t => rfl

private theorem read8_write8 (m : Memory) (p a : Addr) (b : BitVec 8) :
    (m.write8 a b).read8 p = (if p = a then b else m.read8 p) := by
  by_cases same : p = a
  · subst p
    simp [Arm64.Memory.read8, Arm64.Memory.write8]
  · simp [Arm64.Memory.read8, Arm64.Memory.write8, same]

set_option maxHeartbeats 5000000 in
theorem sameRecord (a b : Memory) (o value used : Addr) {i : Nat} (inside : i < 16) :
    ((a.write64 o value).write64 (o + 8#64) used).read8 (o + BitVec.ofNat 64 i) =
    ((b.write64 o value).write64 (o + 8#64) used).read8 (o + BitVec.ofNat 64 i) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) [Arm64.Memory.write64, read8_write8, BitVec.add_assoc, BitVec.add_right_inj]

theorem outputObservations {a b af bf : CallState} (ae : Entry a) (be : Entry b)
    (out : a.call.output.base = b.call.output.base)
    (publicView : a.call.bytes.take 5 = b.call.bytes.take 5)
    (ar : callReference a af) (br : callReference b bf) :
    readGpr af.machine 10#5 = readGpr bf.machine 10#5 ∧
    (readGpr af.machine 10#5 = some 0#64 →
      ∀ i < 16, af.machine.mem.get? ((a.call.output.base + BitVec.ofNat 64 i).toNat) =
        bf.machine.mem.get? ((b.call.output.base + BitVec.ofNat 64 i).toNat)) := by
  have reference : SnappyReference.readLength a.call.bytes = SnappyReference.readLength b.call.bytes := by
    rw [← Snappy.ReadLength.reference_take_five a.call.bytes,
      ← Snappy.ReadLength.reference_take_five b.call.bytes, publicView]
  unfold callReference at ar br
  rw [reference] at ar
  cases value : SnappyReference.readLength b.call.bytes with
  | none =>
    simp only [value] at ar br
    refine ⟨ar.1.trans br.1.symm, fun zero => ?_⟩
    rw [ar.1] at zero
    contradiction
  | some result =>
    obtain ⟨size, used⟩ := result
    simp only [value] at ar br
    refine ⟨ar.1.trans br.1.symm, fun _ i inside => ?_⟩
    have firstMap : ((referenceMemory a size used).perm (a.call.output.base + BitVec.ofNat 64 i)).isSome = true := by
      simpa only [referenceMemory, perm_write64] using outputMapped ae inside
    have secondMap : ((referenceMemory b size used).perm (b.call.output.base + BitVec.ofNat 64 i)).isSome = true := by
      simpa only [referenceMemory, perm_write64] using outputMapped be inside
    rw [ar.2 _ firstMap, br.2 _ secondMap]
    simp only [referenceMemory, out]
    rw [sameRecord _ _ _ _ _ inside]

end Snappy.ReadLength.RISCV64
