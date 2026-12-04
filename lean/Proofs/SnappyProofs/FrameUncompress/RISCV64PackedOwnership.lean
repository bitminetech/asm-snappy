import SnappyProofs.FrameUncompress.RISCV64CompressedPayload
import SnappyProofs.FrameUncompress.RISCV64PayloadOwnership
import SnappyProofs.FrameUncompress.RISCV64BlockOwnership

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open Snappy.ReadLength.RISCV64 (Event site)
open Snappy.UncompressBlock.RISCV64 (publicSchedule)

theorem blockSourceOwned {start : Invocation} (entry : Entry start) (history : List Event)
    (read10 : StackWritten start.place history 10) (read11 : StackWritten start.place history 11) :
    Owned start.place history (blockSourceTrace start.place) := by
  unfold blockSourceTrace
  refine Owned.cons (stackReadOwned entry _ (by decide) 10 read10) ?_
  refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
  refine Owned.cons (stackWriteOwned entry _ (by decide) 10) ?_
  refine Owned.cons (stackReadOwned entry _ (by decide) 11 read11.extend.extend.extend) ?_
  exact Owned.cons (wrapperFetch entry _ (by decide)) (stackWriteOwned entry _ (by decide) 11)

theorem blockDestOwned {start : Invocation} (entry : Entry start) (history : List Event) :
    Owned start.place history (blockDestTrace start.place) :=
  Owned.cons (wrapperFetch entry _ (by decide))
    (Owned.cons (wrapperFetch entry _ (by decide)) (Owned.cons (stackWriteOwned entry _ (by decide) 12)
      (stackWriteOwned entry _ (by decide) 13)))

theorem blockSetupOwned {start : Invocation} (entry : Entry start) (history : List Event) :
    Owned start.place history (blockSetupTrace start.place) :=
  Owned.cons (wrapperFetch entry _ (by decide))
    (Owned.cons (wrapperFetch entry _ (by decide)) (wrapperFetch entry _ (by decide)))

theorem packedSource10 (p : Placement) : StackWritten p (blockSourceTrace p) 10 :=
  fun _ small => coverSiteStore (by simp [blockSourceTrace] : site p.code 292 2 [⟨.write, stackSlot p 10, 8⟩] ∈ _) small

theorem packedSource11 (p : Placement) : StackWritten p (blockSourceTrace p) 11 :=
  fun _ small => coverSiteStore (by simp [blockSourceTrace] : site p.code 300 2 [⟨.write, stackSlot p 11, 8⟩] ∈ _) small

theorem packedDest12 (p : Placement) : StackWritten p (blockDestTrace p) 12 :=
  fun _ small => coverSiteStore (by simp [blockDestTrace] : site p.code 308 2 [⟨.write, stackSlot p 12, 8⟩] ∈ _) small

theorem packedDest13 (p : Placement) : StackWritten p (blockDestTrace p) 13 :=
  fun _ small => coverSiteStore (by simp [blockDestTrace] : site p.code 310 2 [⟨.write, stackSlot p 13, 8⟩] ∈ _) small

theorem compressedPayloadOwned {start : Invocation} (entry : Entry start) (before : Cursor start)
    {used packed n taken : Nat} {old : ByteArray} (ready : AtBlockSource start before used packed n taken old)
    (capacity : 24 + start.place.length ≤ start.place.capacity)
    (source : used + 8 + packed ≤ start.place.bytes.size) (history : List Event)
    (source10 : StackWritten start.place history 10) (source11 : StackWritten start.place history 11)
    (verified : SnappyProofs.Equal blockExpected) :
    Owned start.place history (compressedPayloadTrace start.place used old.size packed n taken) := by
  let p := start.place
  have sp : before.cpu.reg 2 = p.stack := ready.loop.stack
  have current := regNat _ _ ready.loop.producedValue
  have outFits : 24 + old.size + n ≤ p.outputBytes.size := by
    change _ ≤ max 8 start.place.capacity
    have room := ready.outputSize
    omega
  obtain ⟨sourceCursor, _, first⟩ := blockSourceReplay entry before ready.pc sp
  obtain ⟨out, _, second⟩ := blockDest entry sourceCursor first.pc ((first.registers 2 (by decide)).trans sp)
    ((first.registers 20 (by decide)).trans ready.loop.output)
  obtain ⟨callee, _, linked⟩ := blockSetupReplay entry out second.pc
    ((second.registers 2 (by decide)).trans ((first.registers 2 (by decide)).trans sp))
  have armed := blockPacked first second linked sp ready.input ready.count ready.parsed current ready.declared
    ready.preamble source outFits
  obtain ⟨_, ran⟩ := blockReplay entry callee armed verified
  let prep := blockSourceTrace p ++ blockDestTrace p ++ blockSetupTrace p
  have wrapper : Owned p history prep :=
    ((blockSourceOwned entry history source10 source11).append (blockDestOwned entry _)).append (blockSetupOwned entry _)
  have src10 : StackWritten p (history ++ prep) 10 := by
    simpa only [prep, List.append_assoc] using (packedSource10 p).prepend (front := history) |>.extend
      (tail := blockDestTrace p ++ blockSetupTrace p)
  have src11 : StackWritten p (history ++ prep) 11 := by
    simpa only [prep, List.append_assoc] using (packedSource11 p).prepend (front := history) |>.extend
      (tail := blockDestTrace p ++ blockSetupTrace p)
  have out12 : StackWritten p (history ++ prep) 12 := by
    simpa only [prep, List.append_assoc] using (packedDest12 p).prepend (front := history ++ blockSourceTrace p)
      |>.extend (tail := blockSetupTrace p)
  have out13 : StackWritten p (history ++ prep) 13 := by
    simpa only [prep, List.append_assoc] using (packedDest13 p).prepend (front := history ++ blockSourceTrace p)
      |>.extend (tail := blockSetupTrace p)
  have srcCover := stackWordPairCovered entry 10 (by decide) src10 src11
  have outCover := stackWordPairCovered entry 12 (by decide) out12 out13
  have nested := blockTraceOwned entry callee armed (history ++ prep) srcCover outCover ran.footprint
  exact (wrapper.append nested).append (wrapperFetch entry _ (by decide))

end Snappy.FrameUncompress.RISCV64
