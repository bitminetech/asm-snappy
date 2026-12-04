import SnappyProofs.CompressBlock.ARM64LayoutSpec
import SnappyProofs.CompressBlock.ARM64WorkExtents
import SnappyProofs.CompressBlock.ARM64SearchState
import SnappyProofs.CompressBlock.ZeroTable

namespace Snappy.CompressBlock.ARM64

open Arm64

theorem callInput_size (s : State) : (callInput s).size = callCount s := by
  simp [callInput, spanBytes]

/-- The ordinary, separated source, table, and output extents needed to
enter the large-block compressor. -/
structure LargeEntry (base : Addr) (s : State) : Prop where
  image : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  descriptor : s.mem.canRead (s.readReg64 .x0) 8 = true
  length : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true
  cursor : s.mem.canRead (s.readReg64 .x2) 8 = true
  large : 17 ≤ callCount s
  count : callCount s ≤ 65536
  scratchNoWrap : (s.readReg64 .x1).toNat + 32768 < 2 ^ 64
  work : WorkExtents base s.mem (callSource s) (s.readReg64 .x1) (callCount s)
  output : OutputExtent base s.mem (callOutput s) (SnappyReference.blockBound (callCount s))
  sourceOutput : ∀ i < callCount s, ∀ j < SnappyReference.blockBound (callCount s),
    callSource s + BitVec.ofNat 64 i ≠ callOutput s + BitVec.ofNat 64 j
  tableOutput : ∀ i < 32768, ∀ j < SnappyReference.blockBound (callCount s),
    s.readReg64 .x1 + BitVec.ofNat 64 i ≠ callOutput s + BitVec.ofNat 64 j

def callGeometry {base : Addr} {s : State} (entry : LargeEntry base s) (level : Nat)
    (levelFit : level ≤ 6) : SearchGeometry where
  base := base
  src := callSource s
  scratch := s.readReg64 .x1
  output := callOutput s
  input := callInput s
  count := by rw [callInput_size]; exact entry.count
  level := level
  levelFit := levelFit
  sourceOutput := by rw [callInput_size]; exact entry.sourceOutput
  tableOutput := by
    rw [callInput_size]
    intro i hi k hk j hj
    unfold slotAddress
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    have cap := (tableCapacity_bounds levelFit).2
    exact entry.tableOutput (2 * i + k) (by omega) j hj

private theorem source_snapshot (s : State) : (callInput s).toList = spanBytes s.mem (callSource s) (callCount s) := by
  simp [callInput, EthLib.Base.toList_eq_data_toList]

/-- The exact linked table initialization and first hash search enter
the encoder invariant on the still-unmodified output buffer. -/
theorem start_search {base : Addr} {s : State} (entry : LargeEntry base s) :
    ∃ (level : Nat) (fit : level ≤ 6) (first : State),
      Within base s first (6214 + 15 * callCount s) ∧ SearchState (callGeometry entry level fit) first ByteArray.empty ∧
      EncodingFrame (callGeometry entry level fit) s.mem first.mem 0 := by
  obtain ⟨seed, level, setup, live, entryPC, image, fit, source, length, cursor, scratch,
    limit, pending, slot, skip, shift, multiplier, hash, work, table, cleared⟩ :=
    initial_search entry.image entry.running entry.pc entry.descriptor entry.length entry.cursor
      entry.large entry.count entry.scratchNoWrap
      (fun _ bound => entry.work.probes (tableCapacity_bounds bound).2 (rows_cover _).symm)
      (fun _ bound => entry.work.initialize entry.image (by have h := (tableCapacity_bounds bound).2; omega))
  let g := callGeometry entry level fit
  have n : (seed.readReg64 .x4).toNat = callCount s := congrArg BitVec.toNat length
  have cursorFit : (seed.readReg64 .x14).toNat ≤ (seed.readReg64 .x4).toNat := by
    rw [slot, n]
    have h := entry.large
    change 1 ≤ callCount s
    omega
  have pendingPos : (seed.readReg64 .x9).toNat < (seed.readReg64 .x14).toNat := by
    rw [pending, slot]
    decide
  have start : SearchCursor (seed.readReg64 .x14).toNat (seed.readReg64 .x13).toNat := by
    rw [slot, skip]
    exact SearchCursor.start (by decide)
  obtain ⟨first, scanned, firstLive, frame, firstImage, firstWork, frameCells, edge⟩ :=
    search_loop image live entryPC fit (by rw [n]; exact entry.count) cursorFit pendingPos limit start
      shift multiplier hash work (by rw [slot]; exact table)
  have firstSource : first.readReg64 .x3 = g.src := frame.source.trans source
  have firstLength : (first.readReg64 .x4).toNat = g.input.size := by
    have chosen : g.input.size = callCount s := callInput_size s
    rw [frame.length, n, chosen]
  have firstScratch : first.readReg64 .x1 = g.scratch := frame.scratch.trans scratch
  have covered : (first.readReg64 .x9).toNat = 0 := by rw [frame.emitStart, pending]; rfl
  have firstPC : SearchEdge base first (tableCapacity level) := by
    rcases edge with tail | ⟨pc, pos, tab, prior, extent, words⟩
    · exact Or.inl tail
    · rw [← frame.emitStart] at pos
      rw [← frame.scratch] at tab
      rw [← frame.length] at extent
      rw [← frame.source] at words
      exact Or.inr ⟨Or.inl ⟨pc, pos⟩, tab, prior, extent, words⟩
  have beforeScratch := (tableCapacity_bounds fit).2
  have blankOutside (a : Addr) (apart : ∀ j < 32768, a ≠ s.readReg64 .x1 + BitVec.ofNat 64 j) :
      first.mem.cells a = s.mem.cells a := by
    have scan : first.mem.cells a = seed.mem.cells a := by
      apply frameCells
      intro i hi k hk
      rw [scratch, slotAddress, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact apart _ (by omega)
    rw [cleared] at scan
    exact scan.trans (zero_table_cells_outside _ _ _ _ (fun i hi => apart i (by omega)))
  have inputCells : CellsAgree first.mem s.mem g.src g.input.size := by
    intro i hi
    apply blankOutside
    exact entry.work.separate i (by change i < (callInput s).size at hi; rwa [callInput_size] at hi)
  have inputData : spanBytes first.mem g.src g.input.size = g.input.toList := by
    rw [spanBytes_eq_of_cells inputCells]
    change spanBytes s.mem (callSource s) (callInput s).size = (callInput s).toList
    rw [callInput_size, source_snapshot]
  have read : ∀ off width, off + width ≤ g.input.size →
      first.mem.canRead (g.src + BitVec.ofNat 64 off) width = true := by
    intro off width fit
    have widthCells : CellsAgree first.mem s.mem (g.src + BitVec.ofNat 64 off) width := by
      intro j hj
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact inputCells (off + j) (by omega)
    apply widthCells.canRead.trans
    apply entry.work.source
    have sizeEq : g.input.size = callCount s := callInput_size s
    rwa [← sizeEq]
  have freshOutput : first.readReg64 .x5 = callOutput s := frame.cursor.trans cursor
  have output : OutputExtent base first.mem (first.readReg64 .x5) (g.capacity - ByteArray.empty.size) := by
    rw [freshOutput, ByteArray.size_empty, Nat.sub_zero]
    have limit : g.capacity = SnappyReference.blockBound (callCount s) := by
      change SnappyReference.blockBound (callInput s).size = _
      rw [callInput_size]
    rw [limit]
    refine ⟨?_, entry.output.outside⟩
    intro off width fit
    have unchanged : CellsAgree first.mem s.mem (callOutput s + BitVec.ofNat 64 off) width := by
      intro j hj
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact blankOutside _ (fun i hi conflict => entry.tableOutput i hi (off + j) (by omega) conflict.symm)
    exact unchanged.canWrite.trans (entry.output.writable off width fit)
  have firstBound := (setup.append scanned).weaken (k := 6214 + 15 * callCount s) (by rw [n]; omega)
  refine ⟨level, fit, first, firstBound, ⟨firstImage, firstLive, firstPC, firstSource, firstLength,
    firstScratch, ?_, inputData, ?_, read, output, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change first.readReg64 .x5 = callOutput s + 0#64
    rw [freshOutput, BitVec.add_zero]
  · rw [covered]
    exact OutputPrefix.start _ _ _
  · rw [source, scratch, n] at firstWork
    change ProbeLayout base first.mem (callSource s) (s.readReg64 .x1) (callInput s).size (tableCapacity level)
    rw [callInput_size]
    exact firstWork
  · change ((first.readReg64 .x6).truncate 32).toNat = _
    rw [frame.shift]
    exact shift
  · change (first.readReg64 .x12).truncate 32 = _
    rw [frame.multiplier]
    exact multiplier
  · rw [frame.limit, limit, n]
    change callCount s - 15 = (callInput s).size - 15
    rw [callInput_size]
  · intro loc _ tableAway
    exact blankOutside loc tableAway

end Snappy.CompressBlock.ARM64
