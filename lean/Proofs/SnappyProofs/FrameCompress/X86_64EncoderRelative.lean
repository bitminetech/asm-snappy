import SnappyProofs.FrameCompress.X86_64EncodePhase
import SnappyProofs.CompressBlock.X86_64Expected

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.CompressBlock.X86_64 (CallState OwnedEntry spanBytes sourceBase callerTarget
  OutsideCallWrites)

abbrev RawRuns := Snappy.CompressBlock.X86_64.runs
abbrev RawPublic := Snappy.CompressBlock.X86_64.publicEq
abbrev RawOutcome := Snappy.CompressBlock.X86_64.sameOutcome

def rawState (s : Invocation) (_ready body : Cpu) (count preamble : Nat) : CallState :=
  ⟨blockBase s.place.code, s.ram, body, s.place.scratch + BitVec.ofNat 64 (32776 + preamble),
    s.place.localBase + 24#64, count⟩

theorem EncoderLayout.owns {s : Invocation} {ready : Cpu} {position count groups : Nat}
    (entry : Entry s) (layout : EncoderLayout s ready position count groups) :
    OwnedEntry (rawState s ready ready count groups) :=
  ⟨layout.callEntry entry, layout.output.symm, layout.cursor.symm, layout.count.symm⟩

theorem EncoderLayout.relativeEntry {s t : Invocation} {a b : Cpu} {position count groups : Nat}
    (same : s.place = t.place)
    (left : EncoderLayout s a position count groups) (right : EncoderLayout t b position count groups)
    (readLeft : ∀ i b, s.place.input.toList[i]? = some b →
      a.mem.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec)
    (readRight : ∀ i byte, t.place.input.toList[i]? = some byte →
      b.mem.read (t.place.source + BitVec.ofNat 64 i) = byte.toBitVec) :
    RawPublic (rawState s a a count groups) (rawState t b b count groups) := by
  have inputEqual : (Snappy.CompressBlock.X86_64.callInput a).toList =
      (Snappy.CompressBlock.X86_64.callInput b).toList := by
    rw [left.inputBytes readLeft, right.inputBytes readRight]
    simp [chunkBytes, same]
  refine ⟨by simp [rawState, same], by simp [rawState, same], by simp [rawState, same], rfl,
    by change a.regs.rdi = b.regs.rdi; rw [left.descriptor, right.descriptor, same],
    by change sourceBase a = sourceBase b; rw [left.source, right.source, same],
    by change a.regs.rsi = b.regs.rsi; rw [left.table, right.table, same],
    by change a.regs.rsp = b.regs.rsp; rw [left.stack, right.stack, same],
    by change callerTarget a = callerTarget b; rw [left.link, right.link, same], ?_⟩
  unfold Snappy.CompressBlock.X86_64.callInput at inputEqual
  simpa only [rawState, Snappy.CompressBlock.X86_64.inputView_list, left.count, right.count] using inputEqual

theorem EncodedBlock.retirement {s : Invocation} {a b : Cpu} {position count groups : Nat}
    {payload : ByteArray} {events : List Observation}
    (run : EncodedBlock s a b position count groups payload events) :
    ∃ observed, RawRuns (rawState s a a count groups) (rawState s a b count groups) events.length observed ∧
      events.flatMap Observation.accesses = encoderAccesses observed := by
  obtain ⟨raw, learned, _, _, history, _, _, observed⟩ := run.measured
  exact ⟨raw, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, history.run⟩, observed⟩

theorem encoder_outcome_bytes {s t : Invocation} {a b u v : Cpu} {position count groups : Nat}
    {payload other : ByteArray} {trace peer : List Observation}
    (left : EncodedBlock s a u position count groups payload trace)
    (right : EncodedBlock t b v position count groups other peer)
    (same : RawOutcome (rawState s a u count groups) (rawState t b v count groups))
    (leftFits : payload.size ≤ SnappyReference.blockBound count)
    (rightFits : other.size ≤ SnappyReference.blockBound count) (countBound : count ≤ 65536) :
    payload.toList = other.toList := by
  obtain ⟨_, size, within, l, r, bytes⟩ := same
  rw [rawState] at l r bytes
  simp only at l r bytes
  have equal l₁ l₂ (one : l₁ ≤ SnappyReference.blockBound count)
      (two : l₂ ≤ SnappyReference.blockBound count) (short : count ≤ 65536)
      (base : Val) (eq : base + BitVec.ofNat 64 l₁ = base + BitVec.ofNat 64 l₂) : l₁ = l₂ := by
    unfold SnappyReference.blockBound at one two
    have h := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l₁ < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : l₂ < 2 ^ 64)] using h
  have lSize := equal _ _ leftFits within countBound _ (left.cursor.symm.trans l)
  have rSize := equal _ _ rightFits within countBound _ (right.cursor.symm.trans r)
  have writtenLeft := left.output
  have writtenRight := right.output
  rw [lSize] at writtenLeft
  rw [rSize] at writtenRight
  exact writtenLeft.symm.trans (bytes.trans writtenRight)

end Snappy.FrameCompress.X86_64
