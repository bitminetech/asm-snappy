import SnappyProofs.CompressBlock.ARM64SearchState

namespace Snappy.CompressBlock.ARM64

open Arm64 EthLib.Networking.Snappy
open EthLib.Networking.Proofs.Snappy.Encode

theorem SearchState.sourceBytes {g : SearchGeometry} {s : State} {out : ByteArray}
    (h : SearchState g s out) :
    (spanBytes s.mem (s.readReg64 .x3) (s.readReg64 .x4).toNat).toByteArray = g.input := by
  rw [h.src, h.size, h.contents, EthLib.Base.toList_eq_data_toList]
  exact ByteArray.ext (by simp)

theorem bytearray_length (a : ByteArray) : a.toList.length = a.size := by
  rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]

private theorem encoded_growth (emitted input : ByteArray) {lo hi offset length : Nat}
    (limit : hi ≤ input.size) :
    (emitCopies offset (emitLiteral emitted input lo hi) length).size =
      emitted.size + (referenceLiteral input lo hi ++ referenceCopies offset length).length := by
  rw [← bytearray_length, EthLib.Base.toList_eq_data_toList, toList_emitCopies, toList_emitLiteral emitted limit]
  simp only [referenceLiteral, referenceCopies, EthLib.Base.toList_eq_data_toList, List.length_append,
    Array.length_toList, ByteArray.size_data, Nat.add_assoc]

private theorem protected_after_table {g : SearchGeometry} {m n : Memory}
    (writes : OutsideTableFrame (tableCapacity g.level) g.scratch m n)
    (layout : ProbeLayout g.base m g.src g.scratch g.input.size (tableCapacity g.level)) :
    CellsAgree n m g.src g.input.size :=
  fun i hi => writes _ (layout.separate i hi)

private theorem range_cells {m n : Memory} {base : Addr} {total : Nat}
    (stable : CellsAgree m n base total) {offset width : Nat} (fits : offset + width ≤ total) :
    CellsAgree m n (base + BitVec.ofNat 64 offset) width := by
  intro i hi
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact stable _ (by omega)

private theorem ProbeFrame.shiftWord {s t : State} (frame : ProbeFrame s t) :
    t.readReg32 .x6 = s.readReg32 .x6 := by
  change (t.readReg64 .x6).truncate 32 = (s.readReg64 .x6).truncate 32
  rw [frame.shift]

private theorem ProbeFrame.multiplierWord {s t : State} (frame : ProbeFrame s t) :
    t.readReg32 .x12 = s.readReg32 .x12 := by
  change (t.readReg64 .x12).truncate 32 = (s.readReg64 .x12).truncate 32
  rw [frame.multiplier]

/-- A search hit strictly extends the certified source prefix and
returns to the checked search invariant at the next machine edge. -/
theorem SearchState.advance {g : SearchGeometry} {s : State} {emitted : ByteArray}
    (h : SearchState g s emitted)
    (hit : (s.pc = g.base + 172#64 ∧ (s.readReg64 .x9).toNat < (s.readReg64 .x10).toNat) ∨
      (s.pc = g.base + 288#64 ∧ s.readReg64 .x9 = s.readReg64 .x10))
    (table : PriorTable s.mem (s.readReg64 .x1) (tableCapacity g.level) ((s.readReg64 .x10).toNat + 1))
    (prior : (s.readReg64 .x15).toNat < (s.readReg64 .x10).toNat)
    (fits : (s.readReg64 .x10).toNat + 4 ≤ (s.readReg64 .x4).toNat)
    (words : s.mem.read32 (s.readReg64 .x3 + s.readReg64 .x10) =
      s.mem.read32 (s.readReg64 .x3 + s.readReg64 .x15)) :
    ∃ done next, Within g.base s done (76 + 31 * g.input.size) ∧ SearchState g done next ∧
      (s.readReg64 .x9).toNat < (done.readReg64 .x9).toNat ∧
      emitted.size ≤ next.size ∧ EncodingFrame g s.mem done.mem next.size := by
  let lo := (s.readReg64 .x9).toNat
  let hi := (s.readReg64 .x10).toNat
  let offset := matchOffset s
  have inputFits := g.count
  have extent := h.room
  have size := h.size
  have priorBound : lo ≤ hi := by
    rcases hit with ⟨_, lt⟩ | ⟨_, eq⟩
    · exact Nat.le_of_lt lt
    · dsimp [lo, hi]
      simp [eq]
  obtain ⟨matched, length, round⟩ := emit_round h.loaded h.running hit prior fits
    (by rwa [size]) words h.sourceGrant h.output (by rwa [size]) (by have b := g.capacityFits; omega) h.sourceApart
  let nextOut := emitCopies offset (emitLiteral emitted g.input lo hi) length
  have enough : hi + length ≤ g.input.size := by
    rw [← round.matchEnd, ← size]
    exact round.endFits
  have countEq : (matched.readReg64 .x10).toNat = hi + length := round.matchEnd
  have offsetEq : offset = hi - (s.readReg64 .x15).toNat := rfl
  have oldInput : spanBytes s.mem (s.readReg64 .x3) (s.readReg64 .x4).toNat = g.input.toList := by
    rw [h.src, size]
    exact h.contents
  have matching := round.copied
  rw [oldInput, countEq] at matching
  have rewritten : pendingLiteral s = referenceLiteral g.input lo hi := by
    unfold pendingLiteral
    rw [h.sourceBytes]
  let burst := referenceLiteral g.input lo hi ++ referenceCopies offset length
  have write := round.bytes
  rw [rewritten] at write
  have startCursor : s.readReg64 .x5 = g.output + BitVec.ofNat 64 emitted.toList.length := by
    rw [bytearray_length]
    exact h.cursor
  have addBytes : nextOut.size = emitted.size + burst.length := encoded_growth emitted g.input (by omega)
  have certificate : OutputPrefix matched.mem g.output g.input nextOut (hi + length) :=
    h.produced.advance inputFits priorBound enough round.minLength
      (by dsimp [offset, hi, matchOffset]; omega)
      (by unfold copyTwoOffsetBound; dsimp [offset, hi, matchOffset] at *; omega)
      (by dsimp [offset, hi, matchOffset]; omega) matching (startCursor ▸ write)
  have suffixFits : burst.length ≤ g.capacity - emitted.size := by
    have budget := certificate.valid.budget
    have cap : g.capacity = 32 + g.input.size + g.input.size / 6 := rfl
    have remainder : hi + length ≤ g.input.size := enough
    omega
  have image := write.loaded h.loaded (fun i hi => h.output.outside i (by change i < burst.length at hi; omega))
  have sourceKeep : CellsAgree matched.mem s.mem g.src g.input.size := by
    apply write.agree
    intro i inside j fit
    rw [← h.src]
    exact h.sourceApart i (by rwa [size]) j (by change j < burst.length at fit; omega)
  have tableKeep : ProbeLayout g.base matched.mem g.src g.scratch g.input.size (tableCapacity g.level) ∧
      PriorTable matched.mem g.scratch (tableCapacity g.level) (hi + 1) := by
    have old : PriorTable s.mem g.scratch (tableCapacity g.level) (hi + 1) := by rwa [← h.scratch]
    exact write.probe h.layout old
      (fun i hi j hj => by rw [← h.src]; exact h.sourceApart i (by rwa [size]) j (by change j < burst.length at hj; omega))
      (fun i hi k hk j hj => h.tableApart i hi k hk j (by change j < burst.length at hj; omega))
  have tShape := round.context
  have src : matched.readReg64 .x3 = g.src := tShape.source.trans h.src
  have len : (matched.readReg64 .x4).toNat = g.input.size := by
    have same : matched.readReg64 .x4 = s.readReg64 .x4 := tShape.length
    rwa [same]
  have tab : matched.readReg64 .x1 = g.scratch := tShape.scratch.trans h.scratch
  have lim : (matched.readReg64 .x8).toNat = g.input.size - 15 := by
    have same : matched.readReg64 .x8 = s.readReg64 .x8 := tShape.limit
    rw [same]
    exact h.margin
  have shift : (matched.readReg32 .x6).toNat = tableShift g.level := by
    have same : matched.readReg32 .x6 = s.readReg32 .x6 := tShape.shiftWord
    rw [same]
    exact h.shift
  have mul : matched.readReg32 .x12 = hashMultiplier := by
    have same : matched.readReg32 .x12 = s.readReg32 .x12 := tShape.multiplierWord
    rw [same]
    exact h.multiplier
  have out : matched.readReg64 .x5 = g.output + BitVec.ofNat 64 nextOut.size := by
    rw [round.cursor, rewritten, h.cursor, addBytes]
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have available : OutputExtent g.base matched.mem (matched.readReg64 .x5) (g.capacity - nextOut.size) := by
    have grant := h.output.afterSpan write suffixFits (by have b := g.capacityFits; omega)
    rw [round.cursor, rewritten]
    have balance : g.capacity - nextOut.size = g.capacity - emitted.size - burst.length := by rw [addBytes]; omega
    rw [balance]
    exact grant
  have readyLayout : ProbeLayout g.base matched.mem (matched.readReg64 .x3) (matched.readReg64 .x1)
      (matched.readReg64 .x4).toNat (tableCapacity g.level) := by
    rw [src, tab, len]
    exact tableKeep.1
  have nextTable : PriorTable matched.mem (matched.readReg64 .x1) (tableCapacity g.level)
      (matched.readReg64 .x10).toNat := by
    rw [tab, countEq]
    intro i hi
    have entry := tableKeep.2 i hi
    have minLength := round.minLength
    omega
  have read : ∀ off width, off + width ≤ (matched.readReg64 .x4).toNat →
      matched.mem.canRead (matched.readReg64 .x3 + BitVec.ofNat 64 off) width = true := by
    rw [src, len]
    intro off width fit
    exact (range_cells sourceKeep fit).canRead.trans (h.sourceRead off width fit)
  obtain ⟨done, progress, live, frame, kept, layout, outside, edge⟩ :=
    advance_round image round.running round.nextPC g.levelFit shift mul
      (by rw [countEq]; have minLength := round.minLength; omega)
      (by rwa [len]) (by rw [lim, len]) read readyLayout nextTable
  have pending : (done.readReg64 .x9).toNat = hi + length := by
    have same : done.readReg64 .x9 = matched.readReg64 .x10 := frame.emitStart
    rwa [same]
  have source : done.readReg64 .x3 = g.src := frame.source.trans src
  have num : (done.readReg64 .x4).toNat = g.input.size := by
    have same : done.readReg64 .x4 = matched.readReg64 .x4 := frame.length
    rwa [same]
  have tablePtr : done.readReg64 .x1 = g.scratch := frame.scratch.trans tab
  have nextCursor : done.readReg64 .x5 = g.output + BitVec.ofNat 64 nextOut.size := frame.cursor.trans out
  rw [src, tab, len] at layout
  rw [tab] at outside
  have stable := protected_after_table outside tableKeep.1
  have sourceEq : spanBytes done.mem g.src g.input.size = g.input.toList := by
    rw [spanBytes_eq_of_cells stable, spanBytes_eq_of_cells sourceKeep, h.contents]
  have outputCells (off width : Nat) (fit : off + width ≤ g.capacity) :
      CellsAgree done.mem matched.mem (g.output + BitVec.ofNat 64 off) width := by
    intro i hi
    apply outside
    intro j hj k hk
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    have within : off + i < g.capacity := by omega
    exact fun clash => g.tableOutput j hj k hk (off + i) within clash.symm
  have outSize : nextOut.size ≤ g.capacity := by omega
  have finalPref : OutputPrefix done.mem g.output g.input nextOut (done.readReg64 .x9).toNat := by
    rw [pending]
    refine ⟨?_, certificate.valid⟩
    have stable := outputCells 0 nextOut.size (by omega)
    rw [bytearray_length]
    rw [BitVec.add_zero] at stable
    exact (spanBytes_eq_of_cells stable).trans (by simpa only [bytearray_length] using certificate.written)
  have finalOut : OutputExtent g.base done.mem (done.readReg64 .x5) (g.capacity - nextOut.size) := by
    rw [nextCursor]
    refine ⟨?_, ?_⟩
    · intro off width fit
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      have w := (outputCells (nextOut.size + off) width (by omega)).canWrite
      have h := available.writable off width fit
      rw [out, BitVec.add_assoc, BitVec.ofNat_add_ofNat] at h
      exact w.trans h
    · intro off fit
      have same := available.outside off fit
      rwa [out] at same
  have path := round.runs.append progress
  rw [size, len] at path
  refine ⟨done, nextOut, path.weaken (by omega), ⟨kept, live, edge, source, num, tablePtr, nextCursor,
    sourceEq, finalPref, ?_, finalOut, layout, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro off width fit
    have grant := read off width (by rwa [len])
    rw [src] at grant
    exact (range_cells stable fit).canRead.trans grant
  · have same : done.readReg32 .x6 = matched.readReg32 .x6 := frame.shiftWord
    rw [same]
    exact shift
  · have same : done.readReg32 .x12 = matched.readReg32 .x12 := frame.multiplierWord
    rw [same]
    exact mul
  · have same : done.readReg64 .x8 = matched.readReg64 .x8 := frame.limit
    rw [same]
    exact lim
  · rw [pending]
    have minLength := round.minLength
    omega
  · rw [addBytes]
    omega
  · intro loc outAway tableAway
    have neverTable : ∀ i < tableCapacity g.level, ∀ k < 2,
        loc ≠ slotAddress g.scratch i + BitVec.ofNat 64 k := by
      intro i hi k hk
      unfold slotAddress
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      have max := (tableCapacity_bounds g.levelFit).2
      exact tableAway (2 * i + k) (by omega)
    have neverOut : ∀ i < burst.length, loc ≠ s.readReg64 .x5 + BitVec.ofNat 64 i := by
      intro i hi
      rw [h.cursor, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact outAway _ (by omega)
    exact (outside loc neverTable).trans (write.outside loc neverOut)

end Snappy.CompressBlock.ARM64
