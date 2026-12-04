import SnappyProofs.FrameUncompress.X86_64LoopMemory
import SnappyProofs.FrameUncompress.X86_64Publish
import SnappyProofs.FrameUncompress.X86_64Refuse

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region)
open Snappy.GetUncompressedLength.X86_64 (disjointSubregions disjointSymm validSubregion readSize_writeSize_q)

structure FinishState (start : Invocation) (s : Cpu) : Prop where
  pc : s.rip = start.place.code + 552#64
  localStack : s.regs.rsp = start.place.frameStart + 8#64
  live : s.ms = none
  cells : CellFrame start s.mem
  saved : SaveSlots start s.mem
  capacity : s.mem.readSize .q start.place.output = start.cpu.mem.readSize .q start.place.output

def FinishState.result (start : Invocation) (s : Cpu) : Except SnappyReference.Refusal (ByteArray × Nat) → Prop
  | .error why => s.regs.rax = BitVec.ofNat 64 why.status
  | .ok (output, used) =>
    s.regs.rax = 0#64 ∧ output.size = start.place.length ∧
      s.mem.readSize .q start.place.consumed = BitVec.ofNat 64 used ∧
      s.mem.readSize .q (start.place.output + 8#64) = 24#64 ∧
      s.mem.readSize .q (start.place.output + 16#64) = BitVec.ofNat 64 start.place.length ∧
      Snappy.UncompressBlock.X86_64.ByteView s.mem (start.place.output + 24#64) output

set_option maxRecDepth 25000 in
set_option maxHeartbeats 13000000 in
theorem publishResult {start : Invocation} (entry : Entry start) {s : Cpu} {used : Nat} {bytes : ByteArray}
    (ready : PublishReady start s) (cursor : CursorValues start s used bytes.size)
    (memory : LoopMemory start s.mem bytes) (full : bytes.size = start.place.length) :
    ∃ final, Path start.place.code (publishEvents start.place) s final ∧
      FinishState start final ∧ FinishState.result start final (.ok (bytes, used)) := by
  let p := start.place
  let o8 : Region := ⟨p.output + 8#64, 8⟩
  let o16 : Region := ⟨p.output + 16#64, 8⟩
  have fit8 : o8.base.toNat = p.output.toNat + 8 := outputNat entry (by have := ready.capacity; omega)
  have fit16 : o16.base.toNat = p.output.toNat + 16 := outputNat entry (by have := ready.capacity; omega)
  have inherited : 24 + bytes.size ≤ p.capacity := by rw [full]; exact ready.capacity
  have prefixBase : (publishedPrefix p bytes).base.toNat = p.output.toNat + 24 :=
    outputNat entry (by change 24 ≤ p.capacity; omega)
  have cap : p.outputBytes.contains (capacitySlot p).base (capacitySlot p).size := by
    change p.output.toNat ≤ p.output.toNat ∧ p.output.toNat + 8 ≤ p.output.toNat + max 8 p.capacity
    exact ⟨Nat.le_refl _, Nat.add_le_add_left (Nat.le_max_left _ _) _⟩
  have source8 : p.outputBytes.contains o8.base 8 := by
    change p.output.toNat ≤ o8.base.toNat ∧ o8.base.toNat + 8 ≤ p.output.toNat + max 8 p.capacity
    rw [fit8]
    have h := Nat.le_max_right 8 p.capacity
    omega
  have source16 : p.outputBytes.contains o16.base 8 := by
    change p.output.toNat ≤ o16.base.toNat ∧ o16.base.toNat + 8 ≤ p.output.toNat + max 8 p.capacity
    rw [fit16]
    have h := Nat.le_max_right 8 p.capacity
    omega
  have prefixRange : p.outputBytes.contains (publishedPrefix p bytes).base bytes.size := by
    have src := outputPartContains entry (offset := 0) (width := bytes.size) (by omega : 24 + 0 + bytes.size ≤ _)
    simpa only [publishedPrefix, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using src
  have out := entry.mutableValid (region := p.outputBytes) (by simp [p, Placement.mutable])
  have used := entry.mutableValid (region := p.consumedWord) (by simp [p, Placement.mutable])
  have write8 := validSubregion (inner := o8) out source8
  have write16 := validSubregion (inner := o16) out source16
  have scratchDifferent := (List.pairwise_cons.mp entry.disjointOwned).1 p.outputBytes (by simp [p])
  have scratchConsumed := (List.pairwise_cons.mp entry.disjointOwned).1 p.consumedWord (by simp [p])
  have outputConsumed := (List.pairwise_cons.mp (List.pairwise_cons.mp entry.disjointOwned).2).1 p.consumedWord (by simp [p])
  have bank := localOwned entry (offset := 64) (width := 48) (by decide) (by decide)
  have cons := localOwned entry (offset := 48) (width := 8) (by decide) (by decide)
  let a := s.mem.writeSize .q p.consumed s.regs.r15
  let b := a.writeSize .q o8.base 24#64
  let c := b.writeSize .q o16.base s.regs.r13
  have putUsed {r : Region} (away : p.consumedWord.disjoint r) : @Stable s.mem a r :=
    stableWrite s.mem used away ⟨Nat.le_refl _, Nat.le_refl _⟩
  have putOffset {r : Region} (away : o8.disjoint r) : @Stable a b r :=
    stableWrite a write8 away ⟨Nat.le_refl _, Nat.le_refl _⟩
  have putLength {r : Region} (away : o16.disjoint r) : @Stable b c r :=
    stableWrite b write16 away ⟨Nat.le_refl _, Nat.le_refl _⟩
  have stableAtStack {r : Region} (owned : p.scratch.contains r.base r.size) : @Stable s.mem c r := by
    have separate := disjointSubregions owned scratchDifferent
    have one := putUsed (disjointSymm (disjointSubregions owned scratchConsumed))
    have two := putOffset (disjointSubregions source8 (disjointSymm separate))
    have three := putLength (disjointSubregions source16 (disjointSymm separate))
    exact (one.trans two).trans three
  have offsetAtLength : o16.disjoint o8 := by
    refine Or.inr (Or.inr (Or.inr ?_))
    change o8.base.toNat + 8 ≤ o16.base.toNat
    rw [fit8, fit16]
    omega
  have capacityAtOffset : o8.disjoint (capacitySlot p) := by
    refine Or.inr (Or.inr (Or.inr ?_))
    change p.output.toNat + 8 ≤ o8.base.toNat
    rw [fit8]
    exact Nat.le_refl _
  have capacityAtLength : o16.disjoint (capacitySlot p) := by
    refine Or.inr (Or.inr (Or.inr ?_))
    change p.output.toNat + 8 ≤ o16.base.toNat
    rw [fit16]
    omega
  have afterOffset : o8.disjoint (publishedPrefix p bytes) := by
    refine Or.inr (Or.inr (Or.inl ?_))
    change o8.base.toNat + 8 ≤ (publishedPrefix p bytes).base.toNat
    rw [fit8, prefixBase]
    omega
  have afterLength : o16.disjoint (publishedPrefix p bytes) := by
    refine Or.inr (Or.inr (Or.inl ?_))
    change o16.base.toNat + 8 ≤ (publishedPrefix p bytes).base.toNat
    rw [fit16, prefixBase]
    omega
  have stable : LoopMemory.Stability p s.mem c bytes := ⟨stableAtStack bank, stableAtStack cons,
    ((putUsed (disjointSymm (disjointSubregions cap outputConsumed))).trans (putOffset capacityAtOffset)).trans
      (putLength capacityAtLength),
    ((putUsed (disjointSymm (disjointSubregions prefixRange outputConsumed))).trans (putOffset afterOffset)).trans
      (putLength afterLength)⟩
  obtain ⟨final, path, pc, live, status, resultMemory, cells, stack⟩ := replayPublish entry ready
  have resulting : final.mem = c := resultMemory
  have kept := memory.retain entry (show CellFrame start c from resulting ▸ cells) inherited stable
  refine ⟨final, path, ⟨pc, stack, live, cells, resulting.symm ▸ kept.saved, resulting.symm ▸ kept.capacityWord⟩,
    ⟨status, full, ?_, ?_, ?_, resulting.symm ▸ kept.decoded⟩⟩
  · rw [resulting]
    have preservedAfterUsed :=
      (putOffset (disjointSubregions source8 outputConsumed)).trans (putLength (disjointSubregions source16 outputConsumed))
    rw [preservedAfterUsed.read used (show p.consumedWord.contains p.consumed 8 from ⟨Nat.le_refl _, Nat.le_refl _⟩)]
    change (s.mem.writeSize .q p.consumed s.regs.r15).readSize .q p.consumed = _
    rw [readSize_writeSize_q, cursor.usedWord]
  · rw [resulting, (putLength offsetAtLength).read write8 (show o8.contains o8.base 8 from ⟨Nat.le_refl _, Nat.le_refl _⟩)]
    exact readSize_writeSize_q _ _ _
  · rw [resulting]
    change (b.writeSize .q o16.base s.regs.r13).readSize .q o16.base = _
    rw [readSize_writeSize_q, cursor.targetWord]

end Snappy.FrameUncompress.X86_64
