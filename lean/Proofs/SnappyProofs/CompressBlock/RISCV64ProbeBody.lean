import SnappyProofs.CompressBlock.RISCV64TableContents
import SnappyProofs.CompressBlock.RISCV64ProbeWords
import SnappyProofs.CompressBlock.RISCV64Hash

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event containsOffset)
open Snappy.UncompressBlock.RISCV64 (Covers OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def probeBodyTrace (start : Call) (position next candidate index : Nat) : List Event :=
  probeEvents start index ++ (windowTrace start.code .nextProbe (start.source + BitVec.ofNat 64 next)
    ++ (hashTrace start.code .next ++ comparisonTrace start position candidate))

def ProbeBodyKeeps (r : Reg) : Prop :=
  r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 15 ∧ r ≠ 26 ∧ r ≠ 28

structure ProbeBody (start : Call) (before after : Cursor start) (level position next candidate index : Nat) : Prop where
  ran : Path image start.code (probeBodyTrace start position next candidate index) before.machine after.machine
  candidateValue : candidate = (before.memory.read16 (tableSlot start index)).toNat
  candidateEarlier : candidate < position
  candidateRegister : after.cpu.reg 15 = BitVec.ofNat 64 candidate
  pc : after.cpu.pc = start.code + (if wordAt start position = wordAt start candidate then 306#64 else 150#64)
  hash : after.cpu.reg 26 = (hashValue (wordAt start next) level).zeroExtend 64
  kept : ∀ r, ProbeBodyKeeps r → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = writeByteList before.memory
    (storeBytes (n := 2) (tableSlot start index) (BitVec.ofNat 16 position))
  invariant : ValidTable start after.memory level (position + 1)
  owns : ∀ past, (∀ i < 2 * tableCapacity level, Covers past (start.scratch + BitVec.ofNat 64 i)) →
    OwnsEvents (fun address => Borrowed start address 1) past (probeBodyTrace start position next candidate index)

/-- Read and replace the table slot, hash the next probe, then execute
the current probe's four-byte comparison against its earlier candidate. -/
theorem executeProbeBody {start : Call} (entry : Entry image start) (a : Cursor start)
    {level position next index : Nat} (valid : level ≤ 6)
    (indexBound : index < tableCapacity level) (posBefore : position < next)
    (nextBound : next ≤ start.input.length - 15) (inputLarge : 17 ≤ start.input.length)
    (prior : ValidTable start a.memory level position)
    (pc : a.cpu.pc = start.code + 166#64) (source : a.cpu.reg 9 = start.source)
    (posReg : a.cpu.reg 25 = BitVec.ofNat 64 position) (nextReg : a.cpu.reg 14 = BitVec.ofNat 64 next)
    (indexReg : a.cpu.reg 26 = BitVec.ofNat 64 index) (scratch : a.cpu.reg 19 = start.scratch)
    (multiplier : a.cpu.reg 27 = 0x1e35a7bd#64) (shift : a.cpu.reg 22 = BitVec.ofNat 64 (tableShift level)) :
    ∃ after : Cursor start, ∃ candidate, ProbeBody start a after level position next candidate index := by
  let candidate := (a.memory.read16 (tableSlot start index)).toNat
  have earlier : candidate < position := prior index indexBound
  have bound := entry.count
  have nextFit : next + 4 ≤ start.input.length := by omega
  have posFit : position + 4 ≤ start.input.length := by omega
  have candFit : candidate + 4 ≤ start.input.length := by omega
  obtain ⟨b, p0, bPC, bCandidate, bKeep, bMem⟩ := probeLookup entry a valid indexBound pc indexReg scratch
  have candReg : b.cpu.reg 15 = BitVec.ofNat 64 candidate := by
    rw [bCandidate]
    dsimp [candidate]
    simp
  have nextAddr : b.cpu.reg 9 + b.cpu.reg Window.nextProbe.index = start.source + BitVec.ofNat 64 next := by
    change b.cpu.reg 9 + b.cpu.reg 14 = _
    rw [bKeep 9 (by decide) (by decide), bKeep 14 (by decide) (by decide), source, nextReg]
  have readable : start.inputRegion.contains (b.cpu.reg 9 + b.cpu.reg Window.nextProbe.index) 4 := by
    rw [nextAddr]
    exact containsOffset (entry.regions start.inputRegion (by simp)) nextFit (by decide)
  obtain ⟨c, p1, cPC, cWord, cKeep, cMem⟩ := loadWindowTrace entry b .nextProbe bPC readable
  rw [nextAddr] at p1
  have hashMul : c.cpu.reg 27 = 0x1e35a7bd#64 :=
    (cKeep 27 (by decide) (by decide) (by decide)).trans ((bKeep 27 (by decide) (by decide)).trans multiplier)
  have hashShift : c.cpu.reg 22 = BitVec.ofNat 64 (tableShift level) :=
    (cKeep 22 (by decide) (by decide) (by decide)).trans ((bKeep 22 (by decide) (by decide)).trans shift)
  obtain ⟨d, p2, dPC, dHash, dKeep, dMem⟩ := hashPairTrace entry c .next level valid cPC hashMul hashShift
  have preserved (r : Reg) (p5 : r ≠ 5) (p6 : r ≠ 6) (p7 : r ≠ 7) (p15 : r ≠ 15) (p26 : r ≠ 26) :
      d.cpu.reg r = a.cpu.reg r :=
    (dKeep r p26).trans ((cKeep r p5 p6 p7).trans (bKeep r p7 p15))
  have dCandidate : d.cpu.reg 15 = BitVec.ofNat 64 candidate :=
    (dKeep 15 (by decide)).trans ((cKeep 15 (by decide) (by decide) (by decide)).trans candReg)
  obtain ⟨after, compared⟩ := compareProbeWords entry d position candidate posFit candFit dPC
    ((preserved 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans source)
    ((preserved 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans posReg) dCandidate
  have stored : after.memory = writeByteList a.memory
      (storeBytes (n := 2) (tableSlot start index) (BitVec.ofNat 16 position)) := by
    rw [compared.memory, dMem, cMem, bMem, posReg]
    congr 2
    exact BitVec.setWidth_ofNat_of_le (by decide) _
  refine ⟨after, candidate, ⟨Path.append p0 (Path.append p1 (Path.append p2 compared.ran)),
    rfl, earlier, (compared.preserved 15 (by decide) (by decide) (by decide) (by decide)).trans dCandidate,
    compared.pc, ?_, ?_, stored, ?_, ?_⟩⟩
  · rw [compared.preserved 26 (by decide) (by decide) (by decide) (by decide)]
    change d.cpu.reg HashSlot.next.output = _
    rw [dHash]
    change c.cpu.reg Window.nextProbe.result = _ at cWord
    change (hashValue ((c.cpu.reg Window.nextProbe.result).setWidth 32) level).zeroExtend 64 = _
    rw [cWord, nextAddr, windowSource entry b nextFit]
    simp
  · intro r kept
    obtain ⟨p5, p6, p7, p15, p26, p28⟩ := kept
    exact (compared.preserved r p5 p6 p7 p28).trans (preserved r p5 p6 p7 p15 p26)
  · rw [stored]
    exact table_store_valid valid prior indexBound (by omega) (by omega)
  · intro past cleared
    unfold probeBodyTrace
    apply OwnsEvents.append (probeOwns level index indexBound past cleared)
    apply OwnsEvents.append
    · exact ownsWindow entry _ _ (nextAddr ▸ readable) _
    · apply OwnsEvents.append
      · exact ownsInstructions start.code [(218, 4), (222, 4)] _ _
      · exact ownsComparison entry position candidate posFit candFit _

end Snappy.CompressBlock.RISCV64
