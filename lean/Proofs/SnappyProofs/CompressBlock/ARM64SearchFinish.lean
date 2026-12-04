import SnappyProofs.CompressBlock.ARM64SearchAdvance
import SnappyProofs.CompressBlock.ARM64TailWrite

namespace Snappy.CompressBlock.ARM64

open Arm64 EthLib.Networking.Snappy
open EthLib.Networking.Proofs.Snappy.Encode

def matchRoundBudget (n : Nat) : Nat := 76 + 31 * n

structure CompressionFinished (g : SearchGeometry) (s ready : State) (bytes : ByteArray) (initialSize : Nat) : Prop where
  ran : Within g.base s ready
    (matchRoundBudget g.input.size * (g.input.size - (s.readReg64 .x9).toNat) + (19 + 6 * g.input.size))
  atRelease : ready.pc = g.base + 812#64
  running : ready.status = .Running
  image : HasImage g.base ready.mem
  output : spanBytes ready.mem g.output bytes.size = bytes.toList
  cursor : ready.readReg64 .x5 = g.output + BitVec.ofNat 64 bytes.size
  reference : SnappyReference.blockElementsEncoding g.input bytes
  extent : initialSize ≤ bytes.size
  effects : EncodingFrame g s.mem ready.mem bytes.size
  tight : bytes.size ≤ g.input.size + g.input.size / 15 + 1

private theorem SearchState.finish_edge {g : SearchGeometry} {s : State} {emitted : ByteArray}
    (h : SearchState g s emitted) (tail : s.pc = g.base + 552#64) :
    ∃ ready bytes, CompressionFinished g s ready bytes emitted.size := by
  have inRange := h.produced.valid.inRange
  have ⟨ready, progress, pc, live, writes, cursor, width⟩ :=
    write_final_literal h.loaded h.running tail (by rwa [h.size]) (by rw [h.size]; exact g.count)
      h.sourceGrant h.output (by rw [h.size]; exact h.room) h.sourceApart
  let complete := emitLiteral emitted g.input (s.readReg64 .x9).toNat g.input.size
  have tailBytes : tailLiteral s = referenceLiteral g.input (s.readReg64 .x9).toNat g.input.size := by
    unfold tailLiteral
    rw [h.sourceBytes, h.size]
  have exactBytes := writes
  rw [tailBytes, h.cursor, ← bytearray_length] at exactBytes
  have ⟨payload, reference⟩ := h.produced.finish g.count exactBytes
  have readyImage := writes.loaded h.loaded (fun i hi => h.output.outside i (by omega))
  have size : complete.size = emitted.size + (tailLiteral s).length := by
    rw [← bytearray_length, tailBytes]
    unfold complete
    simp only [EthLib.Base.toList_eq_data_toList, toList_emitLiteral emitted (Nat.le_refl _),
      List.length_append, Array.length_toList, ByteArray.size_data, referenceLiteral]
  have next : ready.readReg64 .x5 = g.output + BitVec.ofNat 64 complete.size := by
    rw [cursor, h.cursor, size, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [h.size] at progress
  refine ⟨ready, complete, ⟨progress.weaken (by omega), pc, live, readyImage, payload, next, reference, ?_, ?_, ?_⟩⟩
  · rw [size]
    omega
  · intro loc outAway _
    apply writes.outside
    intro i hi
    rw [h.cursor, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact outAway _ (by omega)
  · exact final_chunk_size emitted g.input _ inRange h.produced.valid.tight

/-- Every linked search edge terminates at the common release block.
The bytes written up to the release are a valid EthLib Snappy encoding. -/
theorem search_finishes {g : SearchGeometry} {s : State} {emitted : ByteArray}
    (h : SearchState g s emitted) :
    ∃ ready bytes, CompressionFinished g s ready bytes emitted.size := by
  generalize remaining : g.input.size - (s.readReg64 .x9).toNat = fuel
  induction fuel using Nat.strongRecOn generalizing s emitted with
  | _ fuel ih =>
    rcases h.edge with tail | ⟨hit, prior, earlier, four, words⟩
    · exact h.finish_edge tail
    · obtain ⟨next, encoded, steps, nextState, advanced, grew, effect⟩ := h.advance hit prior earlier four words
      have within := nextState.produced.valid.inRange
      have less : g.input.size - (next.readReg64 .x9).toNat < fuel := by omega
      obtain ⟨ready, bytes, endProof⟩ := ih _ less nextState rfl
      have measure : (g.input.size - (next.readReg64 .x9).toNat) + 1 ≤
          g.input.size - (s.readReg64 .x9).toNat := by omega
      have budget := Nat.mul_le_mul_left (matchRoundBudget g.input.size) measure
      rw [Nat.mul_add, Nat.mul_one] at budget
      have ran : Within g.base s ready
          (matchRoundBudget g.input.size * (g.input.size - (s.readReg64 .x9).toNat) + (19 + 6 * g.input.size)) := by
        apply (steps.append endProof.ran).weaken
        unfold matchRoundBudget at budget ⊢
        omega
      exact ⟨ready, bytes, { endProof with
        ran := ran
        extent := Nat.le_trans grew endProof.extent
        effects := effect.trans endProof.effects endProof.extent }⟩

end Snappy.CompressBlock.ARM64
