import SnappyProofs.CompressBlock.RISCV64LoadWindow

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event pcEven_offset containsOffset)
open SnappyProofs.ARM64Memory (read32_eq_of_cells)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def compareWords : Site := ⟨302, .base 0xf7c394e3, .BTYPE (-152, .Regidx 28, .Regidx 7, .BNE)⟩

def wordAt (start : Call) (i : Nat) : BitVec 32 :=
  start.memory.read32 (start.source + BitVec.ofNat 64 i)

theorem windowSource {start : Call} (entry : Entry image start) (c : Cursor start)
    {i : Nat} (fits : i + 4 ≤ start.input.length) :
    windowValue c.memory (start.source + BitVec.ofNat 64 i) = (wordAt start i).zeroExtend 64 := by
  rw [windowValue_read32, wordAt]
  congr 1
  apply read32_eq_of_cells
  intro j hj
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  apply c.readonlyCell entry (region := start.inputRegion) (by simp)
  exact containsOffset (entry.regions start.inputRegion (by simp))
    (by change i + j + 1 ≤ start.input.length; omega) (by decide)

private theorem sameWords (x y : BitVec 32) :
    branchTaken .BNE (x.zeroExtend 64) (y.zeroExtend 64) = decide (x ≠ y) := by
  have equality : x.zeroExtend 64 = y.zeroExtend 64 ↔ x = y := by
    constructor
    · intro wide
      have low := congrArg (fun w : Addr => w.setWidth 32) wide
      simpa using low
    · intro same
      rw [same]
  by_cases same : x = y
  · subst y
    simp [branchTaken]
  · have different : x.setWidth 64 ≠ y.setWidth 64 := fun wide => same (equality.mp wide)
    simp [branchTaken, different, same]

def comparisonTrace (start : Call) (position candidate : Nat) : List Event :=
  windowTrace start.code .probe (start.source + BitVec.ofNat 64 position) ++
  windowTrace start.code .candidate (start.source + BitVec.ofNat 64 candidate) ++
  [Snappy.ReadLength.RISCV64.site start.code 302 4]

theorem ownsComparison {start : Call} (entry : Entry image start) (position candidate : Nat)
    (posFit : position + 4 ≤ start.input.length) (candFit : candidate + 4 ≤ start.input.length)
    (past : List Event) :
    Snappy.UncompressBlock.RISCV64.OwnsEvents (fun a => Borrowed start a 1) past
      (comparisonTrace start position candidate) := by
  unfold comparisonTrace
  apply Snappy.UncompressBlock.RISCV64.OwnsEvents.append
  · apply Snappy.UncompressBlock.RISCV64.OwnsEvents.append
    · exact ownsWindow entry _ _ (containsOffset (entry.regions start.inputRegion (by simp)) posFit (by decide)) _
    · exact ownsWindow entry _ _ (containsOffset (entry.regions start.inputRegion (by simp)) candFit (by decide)) _
  · apply Snappy.UncompressBlock.RISCV64.OwnsEvents.noWritesNeeded
    intro event member op seen read lane fits
    obtain rfl := List.mem_singleton.mp member
    exact (List.not_mem_nil (read_in_data seen read)).elim

structure ProbeCompared (start : Call) (before after : Cursor start) (position candidate : Nat)
    (trace : List Event) : Prop where
  ran : Path image start.code trace before.machine after.machine
  steps : trace.length = 23
  pc : after.cpu.pc = start.code + (if wordAt start position = wordAt start candidate then 306#64 else 150#64)
  preserved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 28 → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory

/-- Compare the current and candidate four-byte windows through their two
actual unsigned byte-load chains and the fetched mismatch branch. -/
theorem compareProbeWords {start : Call} (entry : Entry image start) (a : Cursor start)
    (position candidate : Nat) (posFit : position + 4 ≤ start.input.length)
    (candFit : candidate + 4 ≤ start.input.length) (pc : a.cpu.pc = start.code + 226#64)
    (source : a.cpu.reg 9 = start.source) (pos : a.cpu.reg 25 = BitVec.ofNat 64 position)
    (cand : a.cpu.reg 15 = BitVec.ofNat 64 candidate) :
    ∃ after : Cursor start, ProbeCompared start a after position candidate (comparisonTrace start position candidate) := by
  have firstAddr : a.cpu.reg 9 + a.cpu.reg Window.probe.index = start.source + BitVec.ofNat 64 position := by
    change a.cpu.reg 9 + a.cpu.reg 25 = _
    rw [source, pos]
  have firstGrant : start.inputRegion.contains (a.cpu.reg 9 + a.cpu.reg Window.probe.index) 4 := by
    rw [firstAddr]
    exact containsOffset (entry.regions start.inputRegion (by simp)) posFit (by decide)
  obtain ⟨b, p0, bPC, bWord, bKeep, bMem⟩ := loadWindowTrace entry a .probe pc firstGrant
  rw [firstAddr] at p0
  have secondAddr : b.cpu.reg 9 + b.cpu.reg Window.candidate.index = start.source + BitVec.ofNat 64 candidate := by
    change b.cpu.reg 9 + b.cpu.reg 15 = _
    rw [bKeep 9 (by decide) (by decide) (by decide), bKeep 15 (by decide) (by decide) (by decide), source, cand]
  have secondGrant : start.inputRegion.contains (b.cpu.reg 9 + b.cpu.reg Window.candidate.index) 4 := by
    rw [secondAddr]
    exact containsOffset (entry.regions start.inputRegion (by simp)) candFit (by decide)
  obtain ⟨c, p1, cPC, cWord, cKeep, cMem⟩ := loadWindowTrace entry b .candidate bPC secondGrant
  rw [secondAddr] at p1
  have currentWord : c.cpu.reg 7 = (wordAt start position).zeroExtend 64 := by
    rw [cKeep 7 (by decide) (by decide) (by decide)]
    change b.cpu.reg Window.probe.result = _
    rw [bWord, firstAddr, windowSource entry a posFit]
  have priorWord : c.cpu.reg 28 = (wordAt start candidate).zeroExtend 64 := by
    change c.cpu.reg Window.candidate.result = _
    rw [cWord, secondAddr, windowSource entry b candFit]
  have retry : c.cpu.pc + (-152 : BitVec 13).signExtend 64 = start.code + 150#64 := by
    rw [cPC]
    change start.code + 302#64 + (-152#64) = _
    bv_omega
  have alignment : Sail.BitVec.access (c.cpu.pc + (-152 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [retry]
    have even : start.code.toNat % 2 = 0 := by have code := entry.codeAlign; omega
    exact pcEven_offset even (by decide)
  obtain ⟨after, last, finalCPU, finalMem⟩ := c.branch entry (site := compareWords) rfl cPC 7 28 (-152) .BNE
    ⟨rfl, rfl⟩ alignment
  have ev : observed c.cpu compareWords = Snappy.ReadLength.RISCV64.site start.code 302 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [cPC]
    rfl
  refine ⟨after, ⟨Path.append (Path.append p0 p1) (.next (ev ▸ last) (.done _)),
    rfl, ?_, ?_, finalMem.trans (cMem.trans bMem)⟩⟩
  · have found : (c.cpu.advance 4).pc = start.code + 306#64 := by
      rw [CPU.advance, cPC, BitVec.add_assoc]
      rfl
    rw [finalCPU, currentWord, priorWord, sameWords, retry, found]
    by_cases foundMatch : wordAt start position = wordAt start candidate <;> simp [foundMatch]
  · intro r p5 p6 p7 p28
    have branchKeeps : after.cpu.reg r = c.cpu.reg r := by rw [finalCPU]; rfl
    exact branchKeeps.trans ((cKeep r p5 p6 p28).trans (bKeep r p5 p6 p7))

end Snappy.CompressBlock.RISCV64
