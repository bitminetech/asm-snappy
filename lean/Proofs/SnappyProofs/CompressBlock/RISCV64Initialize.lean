import SnappyProofs.CompressBlock.RISCV64Body
import SnappyProofs.CompressBlock.RISCV64Seed
import SnappyProofs.CompressBlock.RISCV64InitTable

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (Covers OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 25000000

private theorem inputLengthReg {start : Call} {c : Cursor start} (input : InputState start c) :
    c.cpu.reg 18 = BitVec.ofNat 64 start.input.length := by
  rw [← input.count]
  simp

def InitializeKeeps (r : Reg) : Prop :=
  r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 22 ∧
  r ≠ 23 ∧ r ≠ 24 ∧ r ≠ 25 ∧ r ≠ 26 ∧ r ≠ 27

def initialIndex (start : Call) (level : Nat) : Nat :=
  (hashValue (wordAt start 1) level).toNat

def initializeTrace (start : Call) (level : Nat) : List Event :=
  (Snappy.ReadLength.RISCV64.site start.code 40 4 :: initializeSizeTrace start.code start.input.length level) ++
    (initializeClearTrace start level ++ (seedTrace start ++ restartTrace start.code))

theorem initializeTrace_public {left right : Call} (shared : PublicEq left right) (level : Nat) :
    initializeTrace left level = initializeTrace right level := by
  simp only [initializeTrace, shared.code, publicLength shared,
    initializeClearTrace_public shared, seedTrace_public shared]

theorem initialIndex_public {left right : Call} (le : Entry image left) (re : Entry image right)
    (shared : PublicEq left right) (large : 17 ≤ left.input.length) (level : Nat) :
    initialIndex left level = initialIndex right level := by
  unfold initialIndex
  rw [sourceWord_public le re shared (by omega : 1 + 4 ≤ left.input.length)]

structure InitializedLarge (start : Call) (before after : Cursor start) (level : Nat) (trace : List Event) : Prop where
  ran : Path image start.code trace before.machine after.machine
  cost : trace.length ≤ 12356
  valid : level ≤ 6
  ready : SearchReady start after level 1 32 (initialIndex start level)
  context : BodyContext start after level 0 ByteArray.empty
  kept : ∀ r, InitializeKeeps r → after.cpu.reg r = before.cpu.reg r
  outside : ∀ a, ¬start.scratchRegion.contains a 1 → after.memory.cells a = before.memory.cells a
  covered : ∀ i < 2 * tableCapacity level, Covers trace (start.scratch + BitVec.ofNat 64 i)
  owns : ∀ past, OwnsEvents (fun a => Borrowed start a 1) past trace
  selected : SelectedTable start.input.length level
  exactTrace : trace = initializeTrace start level

/-- Choose the least suitable table size up to the cap, clear its
active entries, and seed the first linked search iteration. -/
theorem initializeLarge {start : Call} (entry : Entry image start) (a : Cursor start)
    (input : InputState start a) (large : 17 ≤ start.input.length) :
    ∃ after : Cursor start, ∃ trace level, InitializedLarge start a after level trace := by
  obtain ⟨b, p0, bCPU, bMem⟩ := dispatch entry a input
  have bPC : b.cpu.pc = start.code + 44#64 := by
    rw [bCPU]
    simp [show ¬start.input.length < 17 by omega]
  have bHeld (r : Reg) : b.cpu.reg r = a.cpu.reg r := by
    rw [bCPU]
    rfl
  have bLength : (b.cpu.reg 18).toNat = start.input.length := by rw [bHeld, input.count]
  obtain ⟨c, sizingTrace, level, sizing⟩ := initializeTableSize entry b bPC bLength
  have cSrc := (sizing.unchanged 9 (by unfold SizeUntouched; decide)).trans ((bHeld 9).trans input.source)
  have cLen := (sizing.unchanged 18 (by unfold SizeUntouched; decide)).trans ((bHeld 18).trans (inputLengthReg input))
  have cTable := (sizing.unchanged 19 (by unfold SizeUntouched; decide)).trans ((bHeld 19).trans input.table)
  obtain ⟨zeroed, zeroTrace, cleared⟩ := initializeZeroTable entry c level sizing.selected.within sizing.pc sizing.registers cTable
  have zeroSrc := (cleared.unchanged 9 (by unfold clearUntouched; decide)).trans cSrc
  have zeroLen := (cleared.unchanged 18 (by unfold clearUntouched; decide)).trans cLen
  have zeroShift := (cleared.unchanged 22 (by unfold clearUntouched; decide)).trans sizing.registers.shift
  obtain ⟨seeded, seededProof⟩ := seedSearch entry zeroed level sizing.selected.within large cleared.pc zeroSrc zeroLen zeroShift
  obtain ⟨after, p4, finalPC, skip, position, finalKeep, finalMem⟩ := restartProbe entry seeded seededProof.pc
  have branch : Retirement image start.code (Snappy.ReadLength.RISCV64.site start.code 40 4) a.machine b.machine :=
    dispatchEvent input ▸ p0
  let pref := Snappy.ReadLength.RISCV64.site start.code 40 4 :: sizingTrace
  let tail := seedTrace start ++ restartTrace start.code
  let trace := pref ++ (zeroTrace ++ tail)
  have ran : Path image start.code trace a.machine after.machine :=
    Path.append (.next branch sizing.ran) (Path.append cleared.ran (Path.append seededProof.executed p4))
  have held (r : Reg) (kept : InitializeKeeps r) : after.cpu.reg r = a.cpu.reg r := by
    obtain ⟨p5, p6, p7, p13, p14, p22, p23, p24, p25, p26, p27⟩ := kept
    exact (finalKeep r p13 p14).trans ((seededProof.unchanged r ⟨p5, p6, p7, p23, p24, p25, p26, p27⟩).trans
      ((cleared.unchanged r ⟨p5, p7⟩).trans ((sizing.unchanged r ⟨p5, p7, p22⟩).trans (bHeld r))))
  have fixed : SearchFixed start after level :=
    ⟨(held 9 (by unfold InitializeKeeps; decide)).trans input.source,
      (held 19 (by unfold InitializeKeeps; decide)).trans input.table,
      (finalKeep 22 (by decide) (by decide)).trans
        ((seededProof.unchanged 22 (by unfold SeedUntouched; decide)).trans zeroShift),
      (finalKeep 23 (by decide) (by decide)).trans seededProof.guard,
      (finalKeep 27 (by decide) (by decide)).trans seededProof.multiplier⟩
  have next : after.cpu.reg 14 = BitVec.ofNat 64 1 := position.trans seededProof.position
  have currentHash : after.cpu.reg 26 = BitVec.ofNat 64 (initialIndex start level) := by
    have sourceWord := windowSource entry zeroed (i := 1) (by omega)
    rw [finalKeep 26 (by decide) (by decide), seededProof.hash, sourceWord]
    simp [initialIndex]
  have stable : after.memory = zeroed.memory := finalMem.trans seededProof.memory
  have initialTable : ValidTable start after.memory level 1 := by
    rw [stable, cleared.memory]
    exact cleared_valid _ sizing.selected.within
  have ready : SearchReady start after level 1 32 (initialIndex start level) :=
    ⟨finalPC, fixed, next, skip, currentHash, hashFits _ sizing.selected.within, by omega,
      SearchCursor.start (by decide), initialTable⟩
  have context : BodyContext start after level 0 ByteArray.empty :=
    ⟨fixed, (held 18 (by unfold InitializeKeeps; decide)).trans (inputLengthReg input),
      (finalKeep 24 (by decide) (by decide)).trans seededProof.pending,
      by simpa only [show BitVec.ofNat 64 ByteArray.empty.size = 0#64 from rfl, BitVec.add_zero] using
        (held 21 (by unfold InitializeKeeps; decide)).trans input.output,
      CertifiedPrefix.start _, PrefixReadback.empty _ _⟩
  refine ⟨after, trace, level, ⟨ran, ?_, sizing.selected.within, ready, context, held, ?_, ?_, ?_, sizing.selected, ?_⟩⟩
  · have cap := (tableRows_bounds sizing.selected.within).2
    have time0 := sizing.cost
    have time1 := cleared.cost
    have time2 := seededProof.steps
    simp only [trace, pref, tail, List.length_append, List.length_cons, time2,
      show (restartTrace start.code).length = 2 by rfl]
    omega
  · intro address outside
    rw [stable, cleared.memory]
    have clearFrame := clearedOutsideScratch entry c.memory 0 (tableRows level)
      (by simpa using (tableRows_bounds sizing.selected.within).2) address outside
    exact clearFrame.trans (congrArg (fun m => m.cells address) (sizing.memory.trans bMem))
  · intro i active
    exact Covers.prepend ((cleared.covered i active).extend (later := tail))
  · intro past
    have first : OwnsEvents (fun a => Borrowed start a 1) past pref :=
      (ownsInstructions start.code [(40, 4)] _ past).append (sizing.owns _)
    exact first.append ((cleared.owns _).append ((ownsSeed entry large _).append
      (ownsInstructions start.code [(144, 4), (148, 2)] _ _)))

  · simp only [trace, pref, tail, initializeTrace, sizing.exactTrace, cleared.exactTrace]

end Snappy.CompressBlock.RISCV64
