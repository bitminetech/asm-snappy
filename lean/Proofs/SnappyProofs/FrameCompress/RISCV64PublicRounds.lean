import SnappyProofs.FrameCompress.RISCV64SuccessfulLoop

noncomputable section

set_option maxRecDepth 20000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event)

private theorem crc_public {s t : Invocation} (place : s.place = t.place)
    {l : Cursor s} {r : Cursor t} {position width : Nat}
    (left : CRCReady s l position width) (right : CRCReady t r position width) :
    crcTrace l position width = crcTrace r position width := by
  unfold crcTrace Snappy.Crc32c.RISCV64.schedule Snappy.Crc32c.RISCV64.setupEvents
    Snappy.Crc32c.RISCV64.payloadStart
  rw [left.pc, right.pc, left.descriptor, right.descriptor, left.source, right.source,
    left.output, right.output, place]

private theorem raw_public {s t : Invocation} (entryL : Entry rawImage s) (entryR : Entry rawImage t)
    (placement : s.place = t.place) {l left : Cursor s} {r right : Cursor t} {position width : Nat}
    {a b : ByteArray} {x y : List Event}
    (lReady : RawReady s l position width) (rReady : RawReady t r position width)
    (lRun : EncoderReturned s rawImage (rawCall l position width) left a x)
    (rRun : EncoderReturned t rawImage (rawCall r position width) right b y) :
    x = y ∧ a = b := by
  apply Snappy.CompressBlock.RISCV64.verified.publicOutcome _ _ (raw_entry entryL lReady) (raw_entry entryR rReady)
    _ lRun.result rRun.result
  have link : l.cpu.reg 1 = r.cpu.reg 1 := by rw [lReady.returnPC, rReady.returnPC, placement]
  have sp : l.cpu.reg 2 = r.cpu.reg 2 := by rw [lReady.stack, rReady.stack, placement]
  exact ⟨congrArg (fun p : Placement => blockBase p.code) placement, link, sp,
    congrArg (fun p : Placement => p.stackAt 80) placement, congrArg (fun p : Placement => p.stackAt 104) placement,
    congrArg (fun p : Placement => chunkAddress p position) placement,
    congrArg (fun p : Placement => rawTarget p width) placement,
    congrArg (fun p : Placement => p.scratch.base + 8#64) placement,
    congrArg (fun p : Placement => (p.bytes.drop position).take width) placement⟩

theorem packet_public {s t : Invocation} (entryL : Entry rawImage s) (entryR : Entry rawImage t)
    (placement : s.place = t.place) {l l' : Cursor s} {r r' : Cursor t} {position cursor wa wb : Nat}
    {dataA dataB packetA packetB : List UInt8} {a b : List Event}
    (left : PacketRound s l l' position cursor wa dataA packetA a)
    (right : PacketRound t r r' position cursor wb dataB packetB b) :
    wa = wb ∧ a = b ∧ packetA = packetB := by
  have width : wa = wb := by rw [left.chosenWidth, right.chosenWidth, placement]
  subst wb
  have input : dataA = dataB := by rw [left.input, right.input, placement]
  obtain ⟨choiceA, _, bytesA, crcA, rawA, builtA, _, traceA, packetAeq⟩ := left.schedule
  obtain ⟨choiceB, _, bytesB, crcB, rawB, builtB, _, traceB, packetBeq⟩ := right.schedule
  obtain ⟨checkA, readA, scheduleA⟩ := builtA.crc
  obtain ⟨checkB, readB, scheduleB⟩ := builtB.crc
  have crc : crcA = crcB := scheduleA.trans ((crc_public placement readA readB).trans scheduleB.symm)
  obtain ⟨rawAtA, readyA, returnedA⟩ := builtA.invoked
  obtain ⟨rawAtB, readyB, returnedB⟩ := builtB.invoked
  obtain ⟨raw, bytes⟩ := raw_public entryL entryR placement readyA readyB returnedA returnedB
  exact ⟨rfl, by rw [traceA, traceB, placement, bytes, crc, raw], by rw [packetAeq, packetBeq, placement, input, bytes]⟩

theorem loop_public {s t : Invocation} (entryL : Entry rawImage s) (entryR : Entry rawImage t)
    (place : s.place = t.place) {position cursor : Nat} {a b : List Event} {x y : List UInt8}
    (left : LoopSchedule s position cursor a x) (right : LoopSchedule t position cursor b y) :
    a = b ∧ x = y := by
  induction left generalizing b y with
  | done position cursor atEnd =>
    cases right with
    | done => exact ⟨by rw [place], rfl⟩
    | step segment _ =>
      have fits := segment.fits
      have nonempty := segment.nonempty
      rw [← place, ← atEnd] at fits
      omega
  | step head _ ih =>
    cases right with
    | @done _ _ atEnd =>
      have fits := head.fits
      have nonempty := head.nonempty
      rw [place, ← atEnd] at fits
      omega
    | step other tail =>
      obtain ⟨sameWidth, sameTrace, samePacket⟩ := packet_public entryL entryR place head other
      rw [← sameWidth, ← samePacket] at tail
      obtain ⟨trace, bytes⟩ := ih tail
      rw [sameTrace, trace, samePacket, bytes]
      exact ⟨rfl,rfl⟩

end Snappy.FrameCompress.RISCV64
