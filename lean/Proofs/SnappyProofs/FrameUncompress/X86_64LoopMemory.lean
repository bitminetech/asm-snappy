import SnappyProofs.FrameUncompress.X86_64LoopCursor
import SnappyProofs.FrameUncompress.X86_64LocalRows

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Region distinctAddresses)
open Snappy.UncompressBlock.X86_64 (ByteView)
open Snappy.GetUncompressedLength.X86_64 (validSubregion disjointSubregions disjointSymm)

def Stable {a b : Mem} (r : Region) : Prop := ∀ address, r.contains address 1 → b.read address = a.read address

theorem Stable.trans {a b c : Mem} {region : Region}
    (first : @Stable a b region) (second : @Stable b c region) : @Stable a c region :=
  fun addr inside => (second addr inside).trans (first addr inside)

theorem Stable.read {a b : Mem} {region : Region} (same : @Stable a b region)
    (ok : region.valid) {address : Val} {words : Size} (guarded : region.contains address words.bytes) :
    b.readSize words address = a.readSize words address := by
  apply Mem.readN_congr
  intro i within
  exact same _ (laneInRegion ok guarded within)

theorem stableWrite (m : Mem) {written read : Region} (valid : written.valid)
    (apart : written.disjoint read) {value address : Val} {size : Size}
    (within : written.contains address size.bytes) :
    @Stable m (m.writeSize size address value) read := by
  intro a loc
  exact storeOutside m valid within value (fun overlaps => distinctAddresses apart overlaps loc)

theorem stableRefl (m : Mem) (region : Region) : @Stable m m region := fun _ _ => rfl

theorem viewAppend {memory : Mem} {base : Val} {prior extra : ByteArray}
    (before : ByteView memory base prior)
    (more : ByteView memory (base + BitVec.ofNat 64 prior.size) extra) :
    ByteView memory base (prior ++ extra) := by
  intro i valid
  by_cases first : i < prior.size
  · rw [ByteArray.getElem_append_left first]
    exact before i first
  · let j := i - prior.size
    have extent : i < prior.size + extra.size := by rwa [ByteArray.size_append] at valid
    have after : j < extra.size := by dsimp [j]; omega
    have index : i = prior.size + j := by dsimp [j]; omega
    have content := more j after
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← index] at content
    rw [ByteArray.getElem_append_right (by omega : prior.size ≤ i)]
    exact content

def publishedPrefix (p : Placement) (bytes : ByteArray) : Region := ⟨p.output + 24#64, bytes.size⟩
def savedBankRegion (p : Placement) : Region := localSlot p 64 48
def consumedAddrSlot (p : Placement) : Region := localSlot p 48 8
def capacitySlot (p : Placement) : Region := ⟨p.output, 8⟩

structure LoopMemory.Stability (p : Placement) (before after : Mem) (prefixBytes : ByteArray) : Prop where
  bank : @Stable before after (savedBankRegion p)
  consumed : @Stable before after (consumedAddrSlot p)
  capacity : @Stable before after (capacitySlot p)
  payload : @Stable before after (publishedPrefix p prefixBytes)

theorem LoopMemory.Stability.trans {p : Placement} {a b c : Mem} {bytes : ByteArray}
    (first : Stability p a b bytes) (last : Stability p b c bytes) : Stability p a c bytes :=
  ⟨first.bank.trans last.bank, first.consumed.trans last.consumed,
    first.capacity.trans last.capacity, first.payload.trans last.payload⟩

set_option maxRecDepth 25000 in
theorem LoopMemory.Stability.localWrite {start : Invocation} (entry : Entry start)
    {memory : Mem} {bytes : ByteArray} (fit : 24 + bytes.size ≤ start.place.capacity)
    {offset : Nat} (spare : offset + 8 ≤ 48 ∨ (56 ≤ offset ∧ offset + 8 ≤ 64)) (value : Val) :
    Stability start.place memory
      (memory.writeSize .q (start.place.frameStart + BitVec.ofNat 64 offset) value) bytes := by
  have fits : offset + 8 ≤ 112 := by rcases spare with a | ⟨_, b⟩ <;> omega
  let r := localSlot start.place offset 8
  have own := localOwned entry (offset := offset) (width := 8) fits (by decide)
  have valid := validSubregion (inner := r)
    (entry.mutableValid (region := start.place.scratch) (by simp [Placement.mutable])) own
  have whole : r.contains (start.place.frameStart + BitVec.ofNat 64 offset) 8 :=
    ⟨Nat.le_refl _, Nat.le_refl _⟩
  have separate := (List.pairwise_cons.mp entry.disjointOwned).1 start.place.outputBytes (by simp)
  have capacity : start.place.outputBytes.contains start.place.output 8 := by
    change start.place.output.toNat ≤ start.place.output.toNat ∧
      start.place.output.toNat + 8 ≤ start.place.output.toNat + max 8 start.place.capacity
    exact ⟨Nat.le_refl _, Nat.add_le_add_left (Nat.le_max_left _ _) _⟩
  have prefixIn := outputPartContains entry (offset := 0) (width := bytes.size) (by omega : 24 + 0 + bytes.size ≤ _)
  have pay : start.place.outputBytes.contains (publishedPrefix start.place bytes).base bytes.size := by
    simpa only [publishedPrefix, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using prefixIn
  refine ⟨stableWrite memory valid ?_ whole, stableWrite memory valid ?_ whole,
    stableWrite memory valid ?_ whole, stableWrite memory valid ?_ whole⟩
  · exact localSeparate entry (by omega) (by decide)
      (Or.inl (by rcases spare with a | ⟨_, b⟩ <;> omega))
  · exact localSeparate entry (by omega) (by decide)
      (by rcases spare with first | ⟨second, _⟩; exact Or.inl first; exact Or.inr second)
  · exact disjointSymm (disjointSubregions capacity (disjointSymm (disjointSubregions own separate)))
  · exact disjointSymm (disjointSubregions pay (disjointSymm (disjointSubregions own separate)))

set_option maxRecDepth 25000 in
theorem outputNat {start : Invocation} (entry : Entry start) {offset : Nat}
    (fits : offset ≤ start.place.capacity) :
    (start.place.output + BitVec.ofNat 64 offset).toNat = start.place.output.toNat + offset := by
  have map := entry.mapped start.place.outputBytes (List.mem_append_right _ (by simp [Placement.mutable]))
  change start.place.output.toNat + max 8 start.place.capacity ≤ 2 ^ 47 at map
  have enough := Nat.le_max_right 8 start.place.capacity
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : start.place.output.toNat + offset < 2 ^ 64)]

set_option maxRecDepth 25000 in
theorem LoopMemory.Stability.workRegion {start : Invocation} (entry : Entry start)
    {a b : Mem} {bytes : ByteArray} {width : Nat} (fits : 24 + bytes.size + width ≤ start.place.capacity)
    (outside : ∀ addr, ¬(⟨start.place.frameStart, 40⟩ : Region).contains addr 1 →
      ¬(⟨start.place.output + 24#64 + BitVec.ofNat 64 bytes.size, width⟩ : Region).contains addr 1 →
      b.read addr = a.read addr) :
    Stability start.place a b bytes := by
  let work : Region := ⟨start.place.frameStart, 40⟩
  let output : Region := ⟨start.place.output + 24#64 + BitVec.ofNat 64 bytes.size, width⟩
  have scratch : start.place.scratch.contains work.base work.size := by
    simpa only [work, localSlot, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      localOwned entry (offset := 0) (width := 40) (by decide) (by decide)
  have scratchOut := (List.pairwise_cons.mp entry.disjointOwned).1 start.place.outputBytes (by simp)
  have outputWithin : start.place.outputBytes.contains output.base output.size := outputPartContains entry fits
  have workOut := disjointSubregions scratch scratchOut
  have bankWithin := localOwned entry (offset := 64) (width := 48) (by decide) (by decide)
  have consumedWithin := localOwned entry (offset := 48) (width := 8) (by decide) (by decide)
  have bank : work.disjoint (savedBankRegion start.place) := by
    simpa only [work, savedBankRegion, localSlot, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      localSeparate entry (left := 0) (right := 64) (m := 40) (n := 48) (by decide) (by decide) (by decide)
  have consumed : work.disjoint (consumedAddrSlot start.place) := by
    simpa only [work, consumedAddrSlot, localSlot, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      localSeparate entry (left := 0) (right := 48) (m := 40) (n := 8) (by decide) (by decide) (by decide)
  have capacity : start.place.outputBytes.contains (capacitySlot start.place).base 8 := by
    change start.place.output.toNat ≤ start.place.output.toNat ∧
      start.place.output.toNat + 8 ≤ start.place.output.toNat + max 8 start.place.capacity
    exact ⟨Nat.le_refl _, Nat.add_le_add_left (Nat.le_max_left _ _) _⟩
  have prefixIn := outputPartContains entry (offset := 0) (width := bytes.size) (by omega : 24 + 0 + bytes.size ≤ _)
  have decoded : start.place.outputBytes.contains (publishedPrefix start.place bytes).base bytes.size := by
    simpa only [publishedPrefix, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using prefixIn
  have follow : output.base.toNat = start.place.output.toNat + (24 + bytes.size) := by
    change (start.place.output + 24#64 + BitVec.ofNat 64 bytes.size).toNat = _
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 (24 + bytes.size) = 24#64 + BitVec.ofNat 64 bytes.size from
      BitVec.ofNat_add 24 bytes.size]
    exact outputNat entry (by omega)
  have begin : (publishedPrefix start.place bytes).base.toNat = start.place.output.toNat + 24 :=
    outputNat entry (by omega)
  have withOutside {region : Region} (workAway : work.disjoint region) (outputAway : output.disjoint region) :
      @Stable a b region := by
    intro addr loc
    exact outside addr (fun h => distinctAddresses workAway h loc) (fun h => distinctAddresses outputAway h loc)
  have apartScratch : output.disjoint start.place.scratch := disjointSubregions outputWithin (disjointSymm scratchOut)
  refine ⟨withOutside bank (disjointSymm (disjointSubregions bankWithin (disjointSymm apartScratch))),
    withOutside consumed (disjointSymm (disjointSubregions consumedWithin (disjointSymm apartScratch))),
    withOutside (disjointSymm (disjointSubregions capacity (disjointSymm workOut))) ?_,
    withOutside (disjointSymm (disjointSubregions decoded (disjointSymm workOut))) ?_⟩
  · refine Or.inr (Or.inr (Or.inr ?_))
    change start.place.output.toNat + 8 ≤ output.base.toNat
    rw [follow]
    omega
  · refine Or.inr (Or.inr (Or.inr ?_))
    change (publishedPrefix start.place bytes).base.toNat + bytes.size ≤ output.base.toNat
    rw [begin, follow, Nat.add_assoc]
    exact Nat.le_refl _

set_option maxRecDepth 25000 in
theorem LoopMemory.retain {start : Invocation} (entry : Entry start) {a b : Mem} {bytes : ByteArray}
    (begin : LoopMemory start a bytes) (finishFrame : CellFrame start b)
    (fit : 24 + bytes.size ≤ start.place.capacity) (same : Stability start.place a b bytes) :
    LoopMemory start b bytes := by
  have scratch := entry.mutableValid (region := start.place.scratch) (by simp [Placement.mutable])
  have output := entry.mutableValid (region := start.place.outputBytes) (by simp [Placement.mutable])
  have bank : (savedBankRegion start.place).valid :=
    validSubregion scratch (localOwned entry (offset := 64) (width := 48) (by decide) (by decide))
  have slot : (consumedAddrSlot start.place).valid :=
    validSubregion scratch (localOwned entry (offset := 48) (width := 8) (by decide) (by decide))
  have capacity : start.place.outputBytes.contains start.place.output 8 := by
    change start.place.output.toNat ≤ start.place.output.toNat ∧
      start.place.output.toNat + 8 ≤ start.place.output.toNat + max 8 start.place.capacity
    exact ⟨Nat.le_refl _, Nat.add_le_add_left (Nat.le_max_left _ _) _⟩
  have capValid := validSubregion (inner := capacitySlot start.place) output capacity
  have outer := outputPartContains entry (offset := 0) (width := bytes.size) (by omega : 24 + 0 + bytes.size ≤ _)
  have payloadWithin : start.place.outputBytes.contains (publishedPrefix start.place bytes).base bytes.size := by
    simpa only [publishedPrefix, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using outer
  have payload := validSubregion (inner := publishedPrefix start.place bytes) output payloadWithin
  have bankWord (i : Nat) (within : i + 8 ≤ 48) :
      b.readSize .q (start.place.frameStart + BitVec.ofNat 64 (64 + i)) =
        a.readSize .q (start.place.frameStart + BitVec.ofNat 64 (64 + i)) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact same.bank.read bank (Snappy.ReadLength.X86_64.containsOffset bank within (by decide))
  refine ⟨finishFrame, ⟨(bankWord 0 (by decide)).trans begin.saved.r15,
    (bankWord 8 (by decide)).trans begin.saved.r14, (bankWord 16 (by decide)).trans begin.saved.r13,
    (bankWord 24 (by decide)).trans begin.saved.r12, (bankWord 32 (by decide)).trans begin.saved.rbp,
    (bankWord 40 (by decide)).trans begin.saved.rbx⟩, ?_, ?_, ?_⟩
  · exact (same.consumed.read slot (show (consumedAddrSlot start.place).contains
      (start.place.frameStart + 48#64) 8 from ⟨Nat.le_refl _, Nat.le_refl _⟩)).trans begin.consumedSlot
  · exact (same.capacity.read capValid (show (capacitySlot start.place).contains
      start.place.output 8 from ⟨Nat.le_refl _, Nat.le_refl _⟩)).trans begin.capacityWord
  · intro i lane
    have inPayload := Snappy.ReadLength.X86_64.containsOffset payload
      (offset := i) (width := 1) (by change i + 1 ≤ bytes.size; omega) (by decide)
    exact (same.payload _ inPayload).trans (begin.decoded i lane)

theorem LoopMemory.appendOutput {start : Invocation} {memory : Mem} {prior after : ByteArray}
    (kept : LoopMemory start memory prior)
    (extra : ByteView memory ((publishedPrefix start.place prior).base + BitVec.ofNat 64 prior.size) after) :
    LoopMemory start memory (prior ++ after) :=
  ⟨kept.frame, kept.saved, kept.consumedSlot, kept.capacityWord, viewAppend kept.decoded extra⟩

end Snappy.FrameUncompress.X86_64
