import SnappyProofs.CompressBlock.RISCV64OutputRef
import SnappyProofs.CompressBlock.RISCV64Resume

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event containsOffset separatedPoint)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)
open EthLib.Networking.Snappy

set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

structure BodyContext (start : Call) (c : Cursor start) (level pending : Nat) (emitted : ByteArray) : Prop where
  fixed : SearchFixed start c level
  sourceLength : c.cpu.reg 18 = BitVec.ofNat 64 start.input.length
  pendingReg : c.cpu.reg 24 = BitVec.ofNat 64 pending
  output : c.cpu.reg 21 = start.target + BitVec.ofNat 64 emitted.size
  cert : CertifiedPrefix start.input.toByteArray emitted pending
  readback : PrefixReadback start c.memory emitted

structure MatchReady (start : Call) (c : Cursor start) (level pending position candidate : Nat) : Prop where
  ordered : pending ≤ position
  pc : c.cpu.pc = start.code + (if pending < position then 306#64 else 404#64)
  previous : candidate < position
  inside : position + 4 ≤ start.input.length
  word : wordAt start position = wordAt start candidate
  index : c.cpu.reg 25 = BitVec.ofNat 64 position
  candidateRegister : c.cpu.reg 15 = BitVec.ofNat 64 candidate
  table : ValidTable start c.memory level (position + 1)

def matchLiteralBytes (start : Call) (emitted : ByteArray) (pending position : Nat) : ByteArray :=
  emitLiteral emitted start.input.toByteArray pending position

def matchLiteralTrace (start : Call) (emitted : ByteArray) (pending position : Nat) : List Event :=
  if pending < position then literalRunTrace start .beforeMatch pending position emitted.size else []

theorem outputTableWord {start : Call} (entry : Entry image start) {before after : Memory}
    {level index offset : Nat} {bytes : List UInt8} (bound : level ≤ 6)
    (inside : index < tableCapacity level)
    (written : OutputWrites before after (start.target + BitVec.ofNat 64 offset) bytes)
    (fits : offset + bytes.length ≤ start.targetRegion.size) :
    after.read16 (tableSlot start index) = before.read16 (tableSlot start index) := by
  have cap := (tableCapacity_bounds bound).2
  have slot : start.scratchRegion.contains (tableSlot start index) 2 :=
    containsOffset (entry.regions start.scratchRegion (by simp))
      (by change 2 * index + 2 ≤ 32768; omega) (by decide)
  have stable (j : Nat) (small : j < 2) : after.cells (tableSlot start index + BitVec.ofNat 64 j) =
      before.cells (tableSlot start index + BitVec.ofNat 64 j) := by
    apply written.outside
    intro i iFits alias
    have scratch := (Snappy.GetUncompressedLength.RISCV64.containedAt
      (entry.regions start.scratchRegion (by simp)) slot small).2
    have target : start.targetRegion.contains (start.target + BitVec.ofNat 64 (offset + i)) 1 :=
      containsOffset (entry.regions start.targetRegion (by simp)) (by omega) (by decide)
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at alias
    exact separatedPoint entry.scratchTarget scratch (alias.symm ▸ target)
  simp only [Arm64.Memory.read16, Arm64.Memory.read8, stable 0 (by decide), stable 1 (by decide)]

theorem outputTablePreserved {start : Call} (entry : Entry image start) {before after : Memory}
    {level position offset : Nat} {bytes : List UInt8} (bound : level ≤ 6)
    (prior : ValidTable start before level position)
    (written : OutputWrites before after (start.target + BitVec.ofNat 64 offset) bytes)
    (fits : offset + bytes.length ≤ start.targetRegion.size) :
    ValidTable start after level position := by
  intro index inside
  rw [outputTableWord entry bound inside written fits]
  exact prior index inside

structure MatchLiteralPrepared (start : Call) (before after : Cursor start) (emitted : ByteArray)
    (level pending position candidate : Nat) : Prop where
  ran : Path image start.code (matchLiteralTrace start emitted pending position) before.machine after.machine
  cost : (matchLiteralTrace start emitted pending position).length ≤ 15 + 7 * (position - pending)
  pc : after.cpu.pc = start.code + 404#64
  source : after.cpu.reg 9 = start.source
  sourceLength : after.cpu.reg 18 = BitVec.ofNat 64 start.input.length
  cursor : after.cpu.reg 21 =
    start.target + BitVec.ofNat 64 (matchLiteralBytes start emitted pending position).size
  index : after.cpu.reg 25 = BitVec.ofNat 64 position
  candidateRegister : after.cpu.reg 15 = BitVec.ofNat 64 candidate
  keeps : ∀ r, copyPreserved r → after.cpu.reg r = before.cpu.reg r
  writes : OutputWrites before.memory after.memory start.target (matchLiteralBytes start emitted pending position).toList
  table : ValidTable start after.memory level (position + 1)
  owns : ∀ past, OwnsEvents (fun a => Borrowed start a 1) past (matchLiteralTrace start emitted pending position)

/-- Reach the match extension with either the pending literal emitted
or the adjacent match's empty literal accounted for. -/
theorem prepareMatchLiteral {start : Call} (entry : Entry image start) (a : Cursor start)
    {level pending position candidate : Nat} {emitted : ByteArray} (valid : level ≤ 6)
    (context : BodyContext start a level pending emitted)
    (ready : MatchReady start a level pending position candidate) :
    ∃ after : Cursor start, MatchLiteralPrepared start a after emitted level pending position candidate := by
  have inside : position ≤ start.input.length := by have within := ready.inside; omega
  by_cases nonempty : pending < position
  · have room := finalLiteralRoom context.cert inside
    rw [emitLiteralSize (start := start) emitted nonempty inside] at room
    have pc : a.cpu.pc = start.code + BitVec.ofNat 64 LiteralLoop.beforeMatch.header := by
      simpa only [ite_eq_left nonempty, LiteralLoop.header, LiteralLoop.offset] using ready.pc
    obtain ⟨after, wrote⟩ := emitLiteralSlice entry a .beforeMatch pending position emitted.size
      nonempty inside pc context.pendingReg ready.index context.fixed.source context.output room
    have exactBytes := toList_emittedLiteral (start := start) emitted nonempty inside
    have priorOutput := context.readback.asWrites
    have additional := wrote.written
    rw [← byteArrayListLength] at additional
    have max := entry.regions start.targetRegion (by simp)
    unfold Snappy.ReadLength.RISCV64.Region.valid at max
    have both := priorOutput.append additional (by rw [byteArrayListLength]; omega)
    have positionFits : (matchLiteralBytes start emitted pending position).toList.length ≤ start.targetRegion.size := by
      rw [byteArrayListLength, matchLiteralBytes, emitLiteralSize (start := start) emitted nonempty inside]
      exact room
    have memory : OutputWrites a.memory after.memory start.target (matchLiteralBytes start emitted pending position).toList := by
      rw [matchLiteralBytes, exactBytes]
      exact both
    refine ⟨after, ⟨?_, ?_, wrote.pc, ?_, ?_, ?_, ?_, ?_, wrote.kept, memory, ?_, ?_⟩⟩
    · simpa only [matchLiteralTrace, ite_eq_left nonempty] using wrote.ran
    · simpa only [matchLiteralTrace, ite_eq_left nonempty] using wrote.cost
    · exact (wrote.kept 9 (by unfold copyPreserved; decide)).trans context.fixed.source
    · exact (wrote.kept 18 (by unfold copyPreserved; decide)).trans context.sourceLength
    · rw [wrote.cursor, matchLiteralBytes, emitLiteralSize emitted nonempty inside]
    · exact (wrote.kept 25 (by unfold copyPreserved; decide)).trans ready.index
    · exact (wrote.kept 15 (by unfold copyPreserved; decide)).trans ready.candidateRegister
    · have positioned : OutputWrites a.memory after.memory (start.target + BitVec.ofNat 64 0)
          (matchLiteralBytes start emitted pending position).toList := by simpa using memory
      exact outputTablePreserved entry valid ready.table positioned (by simpa using positionFits)
    · intro past
      simpa only [matchLiteralTrace, ite_eq_left nonempty] using wrote.owns past
  · have encoded : matchLiteralBytes start emitted pending position = emitted := by
      rw [matchLiteralBytes, emitLiteral, ite_eq_right nonempty]
    refine ⟨a, ⟨?_, ?_, by simpa only [ite_eq_right nonempty] using ready.pc,
      context.fixed.source, context.sourceLength, ?_, ready.index, ready.candidateRegister,
      fun _ _ => rfl, ?_, ready.table, ?_⟩⟩
    · rw [matchLiteralTrace, ite_eq_right nonempty]
      exact .done _
    · rw [matchLiteralTrace, ite_eq_right nonempty]
      simp
    · rw [encoded, context.output]
    · rw [encoded]
      exact context.readback.asWrites
    · intro past
      rw [matchLiteralTrace, ite_eq_right nonempty]
      trivial

end Snappy.CompressBlock.RISCV64
