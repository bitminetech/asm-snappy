import SnappyProofs.ReadLength.RISCV64Footprint

noncomputable section

namespace Snappy.ReadLength.RISCV64
open SnappyProofs.RISCV64Scalar

theorem cellsOutsideWord {memory : Memory} {a value address : Addr}
    (apart : ∀ k : Fin 8, address ≠ a + BitVec.ofNat 64 k.val) :
    (memory.write64 a value).cells address = memory.cells address := by
  have h0 : address ≠ a := by simpa using apart ⟨0, by decide⟩
  have h1 : address ≠ a + 1#64 := apart ⟨1, by decide⟩
  have h2 : address ≠ a + 2#64 := apart ⟨2, by decide⟩
  have h3 : address ≠ a + 3#64 := apart ⟨3, by decide⟩
  have h4 : address ≠ a + 4#64 := apart ⟨4, by decide⟩
  have h5 : address ≠ a + 5#64 := apart ⟨5, by decide⟩
  have h6 : address ≠ a + 6#64 := apart ⟨6, by decide⟩
  have h7 : address ≠ a + 7#64 := apart ⟨7, by decide⟩
  simp [Arm64.Memory.write64, Arm64.Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7]

theorem separatedPoint {r q : Region} {p : Addr} (apart : r.disjoint q)
    (left : r.contains p 1) (right : q.contains p 1) : False := by
  obtain ⟨lowR, highR⟩ := left
  obtain ⟨lowQ, highQ⟩ := right
  rcases apart with zero | zero | before | before <;> omega

theorem storedWord_keepsCode {s : CallState} (entry : Entry s) {memory : Memory}
    {offset : Nat} {value : Addr} (inside : offset + 8 ≤ s.call.output.size)
    {address : Addr} (code : s.call.executable.contains address 1) :
    (memory.write64 (s.call.output.base + BitVec.ofNat 64 offset) value).cells address =
      memory.cells address := by
  apply cellsOutsideWord
  intro k same
  have covered := k.isLt
  have dst : s.call.output.contains
      (s.call.output.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 k.val) 1 := by
    have atByte := containsOffset entry.outputValid (offset := offset + k.val) (width := 1)
      (by omega) (by decide)
    simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using atByte
  rw [← same] at dst
  exact separatedPoint entry.outputSeparateCode dst code

theorem storedWord_keepsImage {s : CallState} (entry : Entry s) {memory : Memory}
    (image : placedImage s.call memory) {offset : Nat} {value : Addr}
    (inside : offset + 8 ≤ s.call.output.size) :
    placedImage s.call (memory.write64 (s.call.output.base + BitVec.ofNat 64 offset) value) := by
  intro j b found
  have small := (List.getElem?_eq_some_iff.mp found).1
  change j < 74 at small
  have code : s.call.executable.contains (s.call.codeBase + BitVec.ofNat 64 j) 1 :=
    containsOffset entry.codeValid (by change j + 1 ≤ 76; omega) (by decide)
  unfold Arm64.Memory.read8
  rw [storedWord_keepsCode entry inside code]
  exact image j b found

end Snappy.ReadLength.RISCV64
