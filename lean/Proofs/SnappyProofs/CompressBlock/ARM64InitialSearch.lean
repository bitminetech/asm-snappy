import SnappyProofs.CompressBlock.ARM64TableSizing
import SnappyProofs.CompressBlock.ARM64TableInit
import SnappyProofs.CompressBlock.ARM64Search
import SnappyProofs.CompressBlock.ARM64Hash
import SnappyProofs.CompressBlock.ARM64ProbeLayout
import SnappyProofs.CompressBlock.ARM64TableRead

namespace Snappy.CompressBlock.ARM64
open Arm64
open SnappyProofs.ARM64Memory

theorem rows_cover (k : Nat) : 8 * (tableCapacity k / 8) = tableCapacity k := by
  unfold tableCapacity
  rw [show 8 + k = 3 + (5 + k) by omega, Nat.pow_add]
  change 8 * (8 * 2 ^ (5 + k) / 8) = 8 * 2 ^ (5 + k)
  omega

private theorem zeroed_image {base ptr : Addr} {m : Memory} {n : Nat}
    (admitted : TableInitAccess base m ptr n) :
    HasImage base (zeroTableMemory m ptr n) := by
  induction n generalizing m ptr with
  | zero => exact admitted
  | succ n ih => exact ih admitted.2.2.2

set_option maxRecDepth 4096 in
/-- For a large source, the linked entry selects the table size, clears
every slot, initializes the hash, and enters the first skip probe with
the original span and a zero predecessor table. -/
theorem initial_search {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (descriptorRead : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (lengthRead : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (cursorRead : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (large : 17 ≤ (s.mem.read64 (s.readReg64 .x0 + 8#64)).toNat)
    (fits : (s.mem.read64 (s.readReg64 .x0 + 8#64)).toNat ≤ 65536)
    (tableNoWrap : (s.readReg64 .x1).toNat + 32768 < 2 ^ 64)
    (layouts : ∀ level ≤ 6, ProbeLayout base
      (zeroTableMemory s.mem (s.readReg64 .x1) (tableCapacity level / 8))
      (s.mem.read64 (s.readReg64 .x0)) (s.readReg64 .x1)
      (s.mem.read64 (s.readReg64 .x0 + 8#64)).toNat (tableCapacity level))
    (scratch : ∀ level ≤ 6, TableInitAccess base s.mem (s.readReg64 .x1) (tableCapacity level / 8)) :
    ∃ st level, Within base s st 6208 ∧ st.status = .Running ∧ st.pc = base + 112#64 ∧
      HasImage base st.mem ∧ level ≤ 6 ∧
      st.readReg64 .x3 = s.mem.read64 (s.readReg64 .x0) ∧
      st.readReg64 .x4 = s.mem.read64 (s.readReg64 .x0 + 8#64) ∧
      st.readReg64 .x5 = s.mem.read64 (s.readReg64 .x2) ∧
      st.readReg64 .x1 = s.readReg64 .x1 ∧
      (st.readReg64 .x8).toNat = (st.readReg64 .x4).toNat - 15 ∧
      st.readReg64 .x9 = 0 ∧ st.readReg64 .x14 = 1 ∧ st.readReg64 .x13 = 32 ∧
      (st.readReg32 .x6).toNat = tableShift level ∧ st.readReg32 .x12 = hashMultiplier ∧
      (st.readReg64 .x11).toNat < tableCapacity level ∧
      ProbeLayout base st.mem (st.readReg64 .x3) (st.readReg64 .x1) (st.readReg64 .x4).toNat
        (tableCapacity level) ∧ PriorTable st.mem (st.readReg64 .x1) (tableCapacity level) 1 ∧
      st.mem = zeroTableMemory s.mem (s.readReg64 .x1) (tableCapacity level / 8) := by
  obtain ⟨enter, enterSteps, enterPC, enterMem, enterRun, startShift, startEntries, srcLen, srcAddr,
    outAddr, tableAddr⟩ := table_setup loaded running pc descriptorRead lengthRead cursorRead large
  have enterImage : HasImage base enter.mem := by rwa [enterMem]
  obtain ⟨sized, level, sizing, sizePC, sizeMem, sizeRun, _, bound, entries, shift, sizedFrame, _, _⟩ :=
    table_sizing (level := 0) enterImage enterRun enterPC (by decide)
      (by rw [startEntries]; rfl) (by rw [startShift]; rfl)
  have sizedImage : HasImage base sized.mem := by rw [sizeMem, enterMem]; exact loaded
  let rows := tableCapacity level / 8
  have rowCount : 8 * rows = tableCapacity level := rows_cover level
  have caps := tableCapacity_bounds bound
  have rowsPositive : 0 < rows := by omega
  obtain ⟨initialized, setup, initPC, initMem, initRun, writeCursor, writeLimit, initShift, initFrame⟩ :=
    table_init_setup sizedImage sizeRun sizePC
  have initializedTable := initFrame.scratch.trans (sizedFrame.table.trans tableAddr)
  have initializedMem := initMem.trans (sizeMem.trans enterMem)
  have clearExtent : (initialized.readReg64 .x17).toNat =
      (initialized.readReg64 .x16).toNat + 16 * ((rows - 1) + 1) := by
    rw [writeLimit, writeCursor, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, entries,
      sizedFrame.table, tableAddr]
    change (((s.readReg64 .x1).toNat + (tableCapacity level * 2 % 2 ^ 64)) % 2 ^ 64) = _
    omega
  have startGrant : TableInitAccess base initialized.mem (initialized.readReg64 .x16) (rows - 1 + 1) := by
    rw [initializedMem, writeCursor, sizedFrame.table, tableAddr, show rows - 1 + 1 = rows by omega]
    exact scratch _ bound
  obtain ⟨cleared, clear, clearPC, clearMem, clearRun, _, _, clearFrame⟩ :=
    zero_table_steps initRun initPC clearExtent startGrant
  have clearedMem : cleared.mem = zeroTableMemory s.mem (s.readReg64 .x1) rows := by
    rw [clearMem, initializedMem, writeCursor, sizedFrame.table, tableAddr,
      show rows - 1 + 1 = rows by omega]
  have clearImage : HasImage base cleared.mem := by
    rw [clearedMem]
    exact zeroed_image (scratch _ bound)
  have clearSize := clearFrame.length.trans (initFrame.length.trans (sizedFrame.length.trans srcLen))
  have clearSource := clearFrame.source.trans (initFrame.source.trans (sizedFrame.source.trans srcAddr))
  have clearOut := clearFrame.cursor.trans (initFrame.cursor.trans (sizedFrame.output.trans outAddr))
  have clearTable := clearFrame.scratch.trans initializedTable
  have clearShift : (cleared.readReg64 .x6).toNat = tableShift level := by
    rw [clearFrame.shift, initShift, shift]
  have probeLayout : ProbeLayout base cleared.mem (cleared.readReg64 .x3) (cleared.readReg64 .x1)
      (cleared.readReg64 .x4).toNat (tableCapacity level) := by
    rw [clearedMem, clearSource, clearTable, clearSize]
    exact layouts _ bound
  obtain ⟨setupHash, hashPrep, prepPC, prepMem, prepRun, limit, pending, active, multiplier,
    prepFrame, prepShift⟩ := hash_setup clearImage clearRun clearPC
  have prepImage : HasImage base setupHash.mem := by rwa [prepMem]
  have read : setupHash.mem.canRead (setupHash.readReg64 .x3 + 1#64) 4 = true := by
    rw [prepMem, prepFrame.source]
    exact probeLayout.sourceRead 1 (by rw [clearSize]; omega)
  have hashShift : (setupHash.readReg32 .x6).toNat = tableShift level := by
    change ((setupHash.readReg64 .x6).truncate 32).toNat = _
    rw [BitVec.toNat_setWidth, prepShift, clearShift]
    unfold tableShift
    omega
  have rangeShift : (setupHash.readReg32 .x6).toNat < 32 := by rw [hashShift]; unfold tableShift; omega
  obtain ⟨hashed, hash, hashPC, hashMem, hashRun, hashedSlot, hashedActive, hashedFrame⟩ :=
    first_hash_steps prepImage prepRun prepPC read multiplier rangeShift
  have hashedImage : HasImage base hashed.mem := by rwa [hashMem]
  obtain ⟨st, start, startPC, startMem, startRun, skip, current, hashIndexReg, startFrame⟩ :=
    search_setup hashedImage hashRun hashPC
  have frames := hashedFrame.trans startFrame
  have spans := prepFrame.trans frames.span
  have mem : st.mem = cleared.mem := startMem.trans (hashMem.trans prepMem)
  have frameSize : st.readReg64 .x4 = s.mem.read64 (s.readReg64 .x0 + 8#64) := spans.length.trans clearSize
  have frameTable : st.readReg64 .x1 = s.readReg64 .x1 := spans.table.trans clearTable
  have frameSource : st.readReg64 .x3 = s.mem.read64 (s.readReg64 .x0) := spans.source.trans clearSource
  have ready : Within base s st 6208 := by
    have all := enterSteps.within.append (sizing.append (setup.within.append
      (clear.within.append (hashPrep.within.append (hash.within.append start.within)))))
    have rowsFit : rows ≤ 2048 := by omega
    exact all.weaken (by omega)
  refine ⟨st, level, ready, startRun, startPC, ?_, bound, frameSource, frameSize, spans.output.trans clearOut,
    frameTable, ?_, frames.emitStart.trans pending, current.trans (hashedActive.trans active), skip,
    ?_, ?_, ?_, ?_, ?_, mem.trans clearedMem⟩
  · rwa [mem]
  · rw [frames.limit, limit, frameSize, clearSize]
    exact BitVec.toNat_sub_of_le (by change 15 ≤ (s.mem.read64 (s.readReg64 .x0 + 8#64)).toNat; omega)
  · change ((st.readReg64 .x6).truncate 32).toNat = _
    rw [frames.shift]
    exact hashShift
  · change (st.readReg64 .x12).truncate 32 = _
    rw [frames.multiplier]
    exact multiplier
  · rw [hashIndexReg, hashedSlot, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), hashShift]
    exact hashIndex_bounded _ bound
  · rwa [mem, spans.source, spans.table, spans.length]
  · rw [mem, clearedMem, frameTable, ← rowCount]
    exact initialized_prior (zero_table_slots _ _ rows (by omega)) (by decide)

end Snappy.CompressBlock.ARM64
