import SnappyProofs.ReadLength.X86_64Group
import SnappyProofs.ReadLength

namespace Snappy.ReadLength.X86_64
open X86

/-- The declared extent and its trusted span count are independent of any
varint byte in the input. The x86 scalar memory model is flat. -/
def loopInput (s : Cpu) (offset : Nat) (remaining : List UInt8) : Prop :=
  s.regs.r9.toNat = offset ∧ s.regs.r10.toNat = offset + remaining.length ∧
  ∀ j b, remaining[j]? = some b →
    s.mem.read (s.regs.rdx + BitVec.ofNat 64 (offset + j)) = b.toBitVec


def loopExecution (base : Val) : Nat → Cpu → Cpu
  | 0, s => s
  | n + 1, s =>
    let next := executeGroup s
    if next.rip = base + 15#64 then loopExecution base n next else next

theorem preserveFrame_compose {a b c : Cpu} (ab : groupFrame a b) (bc : groupFrame b c) :
    groupFrame a c :=
  ⟨bc.1.trans ab.1, bc.2.1, bc.2.2.1.trans ab.2.2.1, bc.2.2.2.1.trans ab.2.2.2.1,
    bc.2.2.2.2.1.trans ab.2.2.2.2.1, bc.2.2.2.2.2.trans ab.2.2.2.2.2⟩

theorem diffOffset (base a b : Val) (different : a ≠ b) :
    base + a ≠ base + b :=
  fun eq => different ((BitVec.add_right_inj base).mp eq)

set_option maxHeartbeats 2000000 in
/-- Unrolled execution of at most five groups, with the next PC controlling
the iteration. Decoded execution ends at the correct epilogue for all input
lists and never modifies memory before publication. -/
theorem run_loop {base : Val} (fuel : Nat) (s : Cpu) (offset : Nat)
    (remaining : List UInt8) (initial : s.ms = none) (pc : s.rip = base + 15#64)
    (loopTarget : canonical (base + 15#64) = true)
    (groupTarget : canonical (base + 38#64) = true)
    (successTarget : canonical (base + 63#64) = true)
    (corruptTarget : canonical (base + 73#64) = true)
    (positive : 0 < fuel) (budget : offset + fuel = 5)
    (input : loopInput s offset remaining) (shift : s.regs.rcx.toNat = 7 * offset)
    (limit : s.regs.r8.toNat < 2 ^ (7 * offset)) :
    let final := loopExecution base fuel s
    groupFrame s final ∧
      match Snappy.ReadLength.scan fuel s.regs.r8.toNat remaining with
      | none => final.rip = base + 73#64
      | some (n, rest) => final.rip = base + 63#64 ∧ final.regs.r8.toNat = n ∧
        final.regs.r9.toNat = offset + (remaining.length - rest.length) := by
  induction fuel generalizing s offset remaining with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨cursor, size, bytes⟩ := input
    have offsetSmall : offset ≤ 4 := by omega
    have cursorBV : s.regs.r9 = BitVec.ofNat 64 offset :=
      BitVec.eq_of_toNat_eq (by rw [cursor, BitVec.toNat_ofNat]; omega)
    let next := executeGroup s
    obtain ⟨frame, result⟩ := execute_group s initial (by omega)
      (by rwa [pc])
      (by rw [pc, BitVec.add_assoc]; exact groupTarget)
      (by rw [pc, BitVec.add_assoc]; exact successTarget)
      (by rw [pc, BitVec.add_assoc]; exact corruptTarget)
    change groupFrame s next at frame
    change groupResult s next at result
    cases remaining with
    | nil =>
      have endSpan : ¬s.regs.r9.toNat < s.regs.r10.toNat := by simp [cursor, size]
      simp only [groupResult, ite_eq_right endSpan] at result
      rw [pc, BitVec.add_assoc] at result
      have stopped : next.rip ≠ base + 15#64 := fun eq =>
        diffOffset base 73#64 15#64 (by decide) (result.symm.trans eq)
      simp only [loopExecution, show executeGroup s = next from rfl, ite_eq_right stopped]
      exact ⟨frame, result⟩
    | cons b rest =>
      have inSpan : s.regs.r9.toNat < s.regs.r10.toNat := by simp [cursor, size]
      have readByte : s.mem.read (s.regs.rdx + s.regs.r9) = b.toBitVec := by
        simpa only [cursorBV, Nat.add_zero] using bytes 0 b rfl
      have byteNat : (b.toBitVec.setWidth 64).toNat = b.toNat := by simp
      have fifth : s.regs.rcx = 28#64 ↔ fuel = 0 := by
        constructor
        · intro eq; rw [eq] at shift; change 28 = _ at shift; omega
        · intro zero; apply BitVec.eq_of_toNat_eq; change s.regs.rcx.toNat = 28; omega
      have groupIndex : 4 - fuel = offset := by omega
      simp only [groupResult, ite_eq_left inSpan, readByte, byteNat, fifth, shift] at result
      obtain ⟨advanced, result⟩ := result
      have nextOffset : next.regs.r9.toNat = offset + 1 := by
        rw [advanced, BitVec.toNat_add, cursor]
        change (offset + 1) % 2 ^ 64 = offset + 1
        omega
      by_cases overflow : fuel = 0 ∧ 16 ≤ b.toNat
      · simp only [ite_eq_left overflow] at result
        rw [pc, BitVec.add_assoc] at result
        have stopped : next.rip ≠ base + 15#64 := fun eq =>
          diffOffset base 73#64 15#64 (by decide) (result.symm.trans eq)
        simp only [loopExecution, show executeGroup s = next from rfl, ite_eq_right stopped,
          Snappy.ReadLength.scan, ite_eq_left overflow]
        exact ⟨frame, result⟩
      · simp only [ite_eq_right overflow] at result
        obtain ⟨value, result⟩ := result
        have combined : next.regs.r8.toNat =
            s.regs.r8.toNat + (b.toNat % 128) * 2 ^ (7 * offset) := by
          rw [value]
          exact (Snappy.ReadLength.combine_value _ _ offset offsetSmall limit).trans (by rw [byteNat])
        by_cases last : b.toNat < 128
        · simp only [ite_eq_left last] at result
          rw [pc, BitVec.add_assoc] at result
          have stopped : next.rip ≠ base + 15#64 := fun eq =>
            diffOffset base 63#64 15#64 (by decide) (result.symm.trans eq)
          simp only [loopExecution, show executeGroup s = next from rfl, ite_eq_right stopped,
            Snappy.ReadLength.scan, ite_eq_right overflow, ite_eq_left last, groupIndex]
          exact ⟨frame, result, combined, by simp [nextOffset]⟩
        · have remain : 0 < fuel := by omega
          simp only [ite_eq_right last] at result
          obtain ⟨back, advancedShift⟩ := result
          rw [pc] at back
          have smallerShift : next.regs.rcx.toNat = 7 * (offset + 1) := by
            rw [advancedShift, BitVec.toNat_add, shift]
            change (7 * offset + 7) % 2 ^ 64 = _
            omega
          have digit : b.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
          have smallerBound : next.regs.r8.toNat < 2 ^ (7 * (offset + 1)) := by
            rw [combined]
            rcases (show offset = 0 ∨ offset = 1 ∨ offset = 2 ∨ offset = 3 ∨ offset = 4 by omega)
              with rfl | rfl | rfl | rfl | rfl <;> simp at limit ⊢ <;> omega
          obtain ⟨mem, live, source, count, output, stack⟩ := frame
          have smallerInput : loopInput next (offset + 1) rest := by
            refine ⟨nextOffset, by rw [count, size]; simp; omega, ?_⟩
            intro j b picked
            have read := bytes (j + 1) b picked
            rw [source, mem]
            simpa only [Nat.add_assoc, Nat.add_comm 1 j] using read
          obtain ⟨tailFrame, tail⟩ := ih next (offset + 1) rest live back
            remain (by omega) smallerInput smallerShift smallerBound
          simp only [loopExecution, show executeGroup s = next from rfl, back, ite_true,
            Snappy.ReadLength.scan, ite_eq_right overflow, ite_eq_right last, groupIndex]
          refine ⟨preserveFrame_compose ⟨mem, live, source, count, output, stack⟩ tailFrame, ?_⟩
          rw [combined] at tail
          cases scan : Snappy.ReadLength.scan fuel
            (s.regs.r8.toNat + b.toNat % 128 * 2 ^ (7 * offset)) rest with
          | none => simpa only [scan] using tail
          | some pair =>
            obtain ⟨value, suffix⟩ := pair
            simp only [scan] at tail
            obtain ⟨done, result, used⟩ := tail
            have ⟨drop, _⟩ := Snappy.ReadLength.scan_some_suffix scan
            have bounded : suffix.length ≤ rest.length := by simp [drop]
            refine ⟨done, result, ?_⟩
            simp only [List.length_cons]
            omega

end Snappy.ReadLength.X86_64
