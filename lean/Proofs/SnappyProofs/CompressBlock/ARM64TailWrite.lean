import SnappyProofs.CompressBlock.ARM64WriteLiteral
import SnappyProofs.CompressBlock.ARM64AfterCopy

namespace Snappy.CompressBlock.ARM64

open Arm64

def tailLiteral (s : State) : List UInt8 :=
  referenceLiteral (spanBytes s.mem (s.readReg64 .x3) (s.readReg64 .x4).toNat).toByteArray
    (s.readReg64 .x9).toNat (s.readReg64 .x4).toNat

set_option maxRecDepth 8192 in
/-- At the tail edge the linked code emits the exact final literal,
or emits nothing when the entire source has already been covered. -/
theorem write_final_literal {base : Addr} {s : State} {capacity : Nat}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 552#64)
    (within : (s.readReg64 .x9).toNat ≤ (s.readReg64 .x4).toNat)
    (bound : (s.readReg64 .x4).toNat ≤ 65536)
    (readable : ∀ i width, i + width ≤ (s.readReg64 .x4).toNat →
      s.mem.canRead (s.readReg64 .x3 + BitVec.ofNat 64 i) width = true)
    (output : OutputExtent base s.mem (s.readReg64 .x5) capacity)
    (room : (s.readReg64 .x4).toNat - (s.readReg64 .x9).toNat + 3 ≤ capacity)
    (separate : ∀ i < (s.readReg64 .x4).toNat, ∀ j < capacity,
      s.readReg64 .x3 + BitVec.ofNat 64 i ≠ s.readReg64 .x5 + BitVec.ofNat 64 j) :
    ∃ t, Within base s t (19 + 6 * (s.readReg64 .x4).toNat) ∧ t.pc = base + 812#64 ∧ t.status = .Running ∧
      WriteSpan s.mem t.mem (s.readReg64 .x5) (tailLiteral s) ∧
      t.readReg64 .x5 = s.readReg64 .x5 + BitVec.ofNat 64 (tailLiteral s).length ∧
      (tailLiteral s).length ≤ capacity := by
  obtain ⟨st, check, mem, live, last, first, source, size, cursor, branch⟩ :=
    final_literal_check loaded running pc
  by_cases rest : (s.readReg64 .x9).toNat < (s.readReg64 .x4).toNat
  · rw [ite_eq_right (Nat.not_le_of_lt rest)] at branch
    have image : HasImage base st.mem := by rwa [mem]
    have grant : OutputExtent base st.mem (st.readReg64 .x5) capacity := by rwa [mem, cursor]
    have read : ∀ i width, i + width ≤ (st.readReg64 .x4).toNat →
        st.mem.canRead (st.readReg64 .x3 + BitVec.ofNat 64 i) width = true := by
      rwa [size, mem, source]
    have apart : ∀ i < (st.readReg64 .x4).toNat, ∀ j < capacity,
        st.readReg64 .x3 + BitVec.ofNat 64 i ≠ st.readReg64 .x5 + BitVec.ofNat 64 j := by
      rwa [size, source, cursor]
    obtain ⟨done, emit, doneLive, donePC, bytes, dst, used⟩ :=
      write_literal .afterScan image live branch (by rwa [first, last]) (by rw [last, size]; omega)
        (by rwa [size]) read grant (by rwa [last, first]) apart
    simp only [mem, source, size, first, last, cursor] at bytes dst used
    change (tailLiteral s).length ≤ _ at used
    have inCap : (tailLiteral s).length ≤ capacity := by omega
    have readyImage := bytes.loaded loaded (fun i hi => output.outside i (by change i < (tailLiteral s).length at hi; omega))
    have step := after_final_literal readyImage doneLive donePC
    have counted := check.within.append (emit.counted.append ((CountedPath.step step (.refl _)).within))
    rw [last, first] at counted
    exact ⟨done.setPC (base + 812#64), counted.weaken (by omega),
      rfl, doneLive, bytes, dst, inCap⟩
  · rw [ite_eq_left (Nat.le_of_not_gt rest)] at branch
    have equal : (s.readReg64 .x9).toNat = (s.readReg64 .x4).toNat := by omega
    have nil : tailLiteral s = [] := by unfold tailLiteral; rw [equal, referenceLiteral.empty]
    rw [nil]
    have noWrite : WriteSpan s.mem st.mem (s.readReg64 .x5) [] := by rw [mem]; exact WriteSpan.nil _ _
    exact ⟨st, check.within.weaken (by omega), branch, live, noWrite, cursor.trans (BitVec.add_zero _).symm, by simp⟩

end Snappy.CompressBlock.ARM64
