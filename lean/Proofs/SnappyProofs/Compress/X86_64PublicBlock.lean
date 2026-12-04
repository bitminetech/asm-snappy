import SnappyProofs.Compress.X86_64ChunkStep

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access CallState TightOwnedEntry publicEq runs sameOutcome outputBase
  sourceBase sourceLength callerTarget spanBytes callInput inputView)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def CalleeRelative : Prop :=
  ∀ {a b u v : CallState} {n m : Nat} {first second : List Access},
    TightOwnedEntry a → TightOwnedEntry b → publicEq a b →
    runs a u n first → runs b v m second → n = m ∧ first = second ∧ sameOutcome u v

theorem EncoderLayout.common_public {s t : Invocation} {x y : Cpu} {index written writtenQ : Nat}
    (same : s.place = t.place) (sameWritten : written = writtenQ)
    (a : EncoderLayout s x index (chunkSize s.place index) written)
    (b : EncoderLayout t y index (chunkSize t.place index) writtenQ)
    (firstReads : ∀ i byte, s.place.input.toList[i]? = some byte →
      x.mem.read (s.place.source + BitVec.ofNat 64 i) = byte.toBitVec)
    (secondReads : ∀ i byte, t.place.input.toList[i]? = some byte →
      y.mem.read (t.place.source + BitVec.ofNat 64 i) = byte.toBitVec) :
    publicEq a.callState b.callState := by
  have linked : chunkSize s.place index = chunkSize t.place index := by rw [same]
  have leftData := a.inputBytes firstReads
  have rightData := b.inputBytes secondReads
  have equalBlock : chunkBytes s index (chunkSize s.place index) =
      chunkBytes t index (chunkSize t.place index) := by unfold chunkBytes; rw [same]
  have input := congrArg (fun value : ByteArray => value.data.toList) (leftData.trans (equalBlock.trans rightData.symm))
  simp only [callInput, inputView, List.toList_data_toByteArray] at input
  refine ⟨?_, ?_, ?_, linked, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold EncoderLayout.callState
    rw [same]
  · unfold EncoderLayout.callState
    rw [same, sameWritten]
  · unfold EncoderLayout.callState
    rw [same]
  · change x.regs.rdi = y.regs.rdi
    rw [a.descriptor, b.descriptor, same]
  · change sourceBase x = sourceBase y
    rw [a.source, b.source, same]
  · change x.regs.rsi = y.regs.rsi
    rw [a.table, b.table, same]
  · change x.regs.rsp = y.regs.rsp
    rw [a.stack, b.stack, same]
  · change callerTarget x = callerTarget y
    rw [a.link, b.link, same]
  · change spanBytes x.mem (sourceBase x) (chunkSize s.place index) =
      spanBytes y.mem (sourceBase y) (chunkSize t.place index)
    rwa [a.count, b.count] at input

private theorem size_of_cursor {n m : Nat} {p : Val}
    (nSmall : n < 2 ^ 64) (mSmall : m < 2 ^ 64)
    (fixed : p + BitVec.ofNat 64 n = p + BitVec.ofNat 64 m) : n = m := by
  have index := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp fixed)
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nSmall, Nat.mod_eq_of_lt mSmall] at index

theorem ChunkTransition.relative {s t : Invocation} (verified : CalleeRelative)
    (firstEntry : Entry s) (secondEntry : Entry t) (placement : s.place = t.place)
    {a b x y : Cpu} {pos : Nat} {elements : List UInt8} {d e : ByteArray} {n m : Nat}
    {ta tb : List Access}
    (left : ChunkTransition s a x pos elements d n ta) (right : ChunkTransition t b y pos elements e m tb) :
    d = e ∧ ta = tb := by
  let p := left.start.layout.callState
  let q := right.start.layout.callState
  let nextP : CallState := {p with cpu := left.after}
  let nextQ : CallState := {q with cpu := right.after}
  have ownsP : TightOwnedEntry p := left.start.layout.owned firstEntry
  have ownsQ : TightOwnedEntry q := right.start.layout.owned secondEntry
  have pub : publicEq p q :=
    left.start.layout.common_public placement (by rw [placement]) right.start.layout left.start.input right.start.input
  have r : runs p nextP left.rawCount left.rawTrace :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, left.encoded.localCall⟩
  have u : runs q nextQ right.rawCount right.rawTrace :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, right.encoded.localCall⟩
  obtain ⟨_, clock, _, amount, fitsAmount, cursorP, cursorQ, bytes⟩ := verified ownsP ownsQ pub r u
  have sharedSize : chunkSize s.place pos = chunkSize t.place pos := by rw [placement]
  have smallAmount : amount < 2 ^ 64 := by
    change amount ≤ SnappyReference.blockBound (chunkSize s.place pos) at fitsAmount
    unfold SnappyReference.blockBound at fitsAmount
    have fit : chunkSize s.place pos ≤ 65536 := Nat.min_le_right _ _
    omega
  have shortP : d.size < 2 ^ 64 := by
    have fit : chunkSize s.place pos ≤ 65536 := Nat.min_le_right _ _
    have := left.encoded.tight
    omega
  have shortQ : e.size < 2 ^ 64 := by
    have fit : chunkSize t.place pos ≤ 65536 := Nat.min_le_right _ _
    have := right.encoded.tight
    omega
  have atP : p.output + BitVec.ofNat 64 d.size = p.output + BitVec.ofNat 64 amount :=
    left.encoded.cursor.symm.trans cursorP
  have atQ : q.output + BitVec.ofNat 64 e.size = q.output + BitVec.ofNat 64 amount :=
    right.encoded.cursor.symm.trans cursorQ
  have sizeP := size_of_cursor shortP smallAmount atP
  have sizeQ := size_of_cursor shortQ smallAmount atQ
  have bytesP := left.encoded.output
  have bytesQ := right.encoded.output
  rw [sizeP] at bytesP
  rw [sizeQ] at bytesQ
  have outputValues : d.toList = e.toList := bytesP.symm.trans (bytes.trans bytesQ)
  constructor
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    simpa only [EthLib.Base.toList_eq_data_toList] using outputValues
  · rw [left.timeline, right.timeline, placement, clock]

end Snappy.Compress.X86_64
