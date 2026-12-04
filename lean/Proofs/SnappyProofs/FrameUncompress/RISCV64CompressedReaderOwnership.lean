import SnappyProofs.FrameUncompress.RISCV64CompressedReader
import SnappyProofs.FrameUncompress.RISCV64PayloadOwnership
import SnappyProofs.FrameUncompress.RISCV64ReaderOwnership

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open Snappy.ReadLength.RISCV64 (Event site expectedTrace epilogue invocationTrace_safe)
open SnappyProofs.RISCV64Scalar

theorem readerSetupOwned {start : Invocation} (entry : Entry start) (history : List Event) :
    Owned start.place history (readerSetupTrace start.place) :=
  Owned.cons (stackWriteOwned entry _ (by decide) 10) (Owned.cons (stackWriteOwned entry _ (by decide) 11)
    (Owned.cons (wrapperFetch entry _ (by decide)) (Owned.cons (wrapperFetch entry _ (by decide))
      (wrapperFetch entry _ (by decide)))))

theorem readerSetup10 (p : Placement) : StackWritten p (readerSetupTrace p) 10 :=
  fun _ small => coverSiteStore (by simp [readerSetupTrace] : site p.code 256 2 [⟨.write, stackSlot p 10, 8⟩] ∈ _) small

theorem readerSetup11 (p : Placement) : StackWritten p (readerSetupTrace p) 11 :=
  fun _ small => coverSiteStore (by simp [readerSetupTrace] : site p.code 258 2 [⟨.write, stackSlot p 11, 8⟩] ∈ _) small

theorem readerOutput12 (p : Placement) (used size : Nat)
    (success : (compressedLength p used size).isSome = true) :
    StackWritten p (expectedTrace (readerBase p.code) (stackSlot p 10) (p.data + BitVec.ofNat 64 (used + 8))
      (stackSlot p 12) (compressedBytes p used size)) 12 := by
  intro i small
  apply coverSiteStore (code := readerBase p.code) (pc := 60) (width := 2) (addr := stackSlot p 12) (size := 8) _ small
  unfold expectedTrace
  apply List.mem_append_right
  change site _ _ _ _ ∈ epilogue _ _ (compressedLength p used size).isSome
  rw [success]
  simp only [epilogue, ite_true, List.mem_cons_self]

theorem readerOutput13 (p : Placement) (used size : Nat)
    (success : (compressedLength p used size).isSome = true) :
    StackWritten p (expectedTrace (readerBase p.code) (stackSlot p 10) (p.data + BitVec.ofNat 64 (used + 8))
      (stackSlot p 12) (compressedBytes p used size)) 13 := by
  intro i small
  have adjacent : stackSlot p 12 + 8#64 = stackSlot p 13 := slotWordNext p 12 (by decide)
  rw [← adjacent]
  apply coverSiteStore (code := readerBase p.code) (pc := 62) (width := 4) (addr := stackSlot p 12 + 8#64) (size := 8) _ small
  unfold expectedTrace
  apply List.mem_append_right
  change site _ _ _ _ ∈ epilogue _ _ (compressedLength p used size).isSome
  rw [success]
  simp only [epilogue, ite_true, List.mem_cons, true_or, or_true]

theorem readerGuardOwned {start : Invocation} (entry : Entry start) (history : List Event)
    (failure large : Bool) (ready : failure = false → StackWritten start.place history 12 ∧ StackWritten start.place history 13) :
    Owned start.place history (readerGuardTrace start.place failure large) := by
  unfold readerGuardTrace
  refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
  cases failure
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨value, consumed⟩ := ready rfl
    refine Owned.cons (stackReadOwned entry _ (by decide) 12 value.extend) ?_
    refine Owned.cons (stackReadOwned entry _ (by decide) 13 consumed.extend.extend) ?_
    refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
    refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
    split
    · exact emptyOwned _ _
    · exact Owned.cons (wrapperFetch entry _ (by decide)) (wrapperFetch entry _ (by decide))
  · exact emptyOwned _ _

theorem compressedReaderOwned {start : Invocation} (entry : Entry start)
    {origin before : Cursor start} {used size : Nat} {out : ByteArray}
    (ready : DataPrelude start origin before used size out 256) (history : List Event) :
    Owned start.place history (compressedReaderTrace start.place used size) := by
  let p := start.place
  let n := compressedLength p used size
  let prefixTrace := readerSetupTrace p
  let readTrace := expectedTrace (readerBase p.code) (stackSlot p 10) (p.data + BitVec.ofNat 64 (used + 8))
    (stackSlot p 12) (compressedBytes p used size)
  have enough := ready.available
  have min := ready.checksumSize
  have fit : used + 8 + (size - 4) ≤ p.bytes.size := by change _ ≤ start.place.bytes.size; omega
  have finite : size - 4 < 2^64 := by have := entry.dataEnd; omega
  have count : (before.cpu.reg 30).toNat = size - 4 := by
    rw [ready.total, BitVec.toNat_ofNat, Nat.mod_eq_of_lt finite]
  obtain ⟨called, _, setup⟩ := readerSetupReplay entry before ready.atBody ready.sp
  have valid := readerReady setup ready.sp ready.atSource count fit
  have desc := stackWordPairCovered entry (trace := history ++ prefixTrace) 10 (by decide)
    (readerSetup10 p).prepend (readerSetup11 p).prepend
  have reader : Owned p (history ++ prefixTrace) readTrace :=
    readerTraceOwned entry called valid _ desc (invocationTrace_safe (readerLeafEntry entry called valid))
  have ownedGuard : Owned p ((history ++ prefixTrace) ++ readTrace)
      (readerGuardTrace p (!n.isSome) (decide (65536 < (n.map Prod.fst).getD 0))) := by
    apply readerGuardOwned entry _ _ _
    intro ok
    have parsed : n.isSome = true := by
      cases h : n.isSome <;> simp_all
    exact ⟨(readerOutput12 p used size parsed).prepend, (readerOutput13 p used size parsed).prepend⟩
  unfold compressedReaderTrace
  exact ((readerSetupOwned entry history).append reader).append (by simpa only [List.append_assoc] using ownedGuard)

end Snappy.FrameUncompress.RISCV64
