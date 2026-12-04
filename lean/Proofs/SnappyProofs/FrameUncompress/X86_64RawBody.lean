import SnappyProofs.FrameUncompress.X86_64RawSetup
import SnappyProofs.FrameUncompress.X86_64RawCopy
import SnappyProofs.FrameUncompress.X86_64ChecksumSetup
import SnappyProofs.FrameUncompress.X86_64LoopCursor

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region distinctAddresses)

def rawDest (p : Placement) (produced : Nat) : Val := p.output + 24#64 + BitVec.ofNat 64 produced

def rawBodyEvents (p : Placement) (offset width produced : Nat) : List (List Access) :=
  rawSetupEvents p ++ rawCopyEvents p (p.data + BitVec.ofNat 64 offset) (rawDest p produced) width ++
    [fetchEvent p.code 297 2]

structure RawBodyReady (start : Invocation) (s : Cpu) (offset width used produced : Nat) : Prop where
  pc : s.rip = start.place.code + 235#64
  live : s.ms = none
  cells : CellFrame start s.mem
  values : CursorValues start s used produced
  source : s.regs.rsi = start.place.data + BitVec.ofNat 64 offset
  length : s.regs.rdi.toNat = width
  bodyFits : offset + width ≤ start.place.bytes.size
  outputFits : 24 + produced + width ≤ start.place.capacity

abbrev rawBytes (p : Placement) (offset width : Nat) : ByteArray :=
  ⟨(inputPart p offset width).toArray⟩

theorem rawBytesLength {p : Placement} {offset width : Nat} (fit : offset + width ≤ p.bytes.size) :
    (rawBytes p offset width).size = width := by
  simp only [ByteArray.size, List.size_toArray]
  exact inputPartLength fit

set_option maxRecDepth 27000 in
set_option maxHeartbeats 16000000 in
theorem replayRawBody {start : Invocation} (entry : Entry start) {s : Cpu} {offset width used produced : Nat}
    (ready : RawBodyReady start s offset width used produced) :
    ∃ final, Path start.place.code (rawBodyEvents start.place offset width produced) s final ∧
      Checksum.Setup start final (rawDest start.place produced) (rawBytes start.place offset width) ∧
      SameCursor s final ∧
      (∀ a, ¬(localSlot start.place 24 8).contains a 1 → ¬(localSlot start.place 32 8).contains a 1 →
        ¬(⟨rawDest start.place produced, width⟩ : Region).contains a 1 → final.mem.read a = s.mem.read a) := by
  let dest := rawDest start.place produced
  let source := start.place.data + BitVec.ofNat 64 offset
  have widthActual := rawBytesLength ready.bodyFits
  obtain ⟨a, p0, prepared⟩ := replayRawSetup entry ready.pc ready.live ready.cells ready.values.stack
  have aFixed := SameCursor.ofVolatile .rdx rfl prepared.keep
  have aSource : a.regs.rsi = source := (prepared.keep .rsi (by decide)).trans ready.source
  have aWidth : a.regs.rdi.toNat = width := (congrArg BitVec.toNat (prepared.keep .rdi (by decide))).trans ready.length
  have aDest : a.regs.rdx = dest := by
    rw [prepared.dest, ready.values.output, ready.values.producedWord]
    unfold dest rawDest
    ac_rfl
  have sourceWithin : start.place.framedBytes.contains a.regs.rsi width := by
    rw [aSource]
    exact inputPartContains entry ready.bodyFits
  have outWithin : start.place.outputBytes.contains a.regs.rdx width := by
    rw [aDest]
    exact outputPartContains entry ready.outputFits
  obtain ⟨b, p1, copied⟩ := replayRawCopy entry prepared.pc prepared.live prepared.cells aWidth sourceWithin outWithin
  have bFixed : SameCursor a b := by
    intro r fixed
    exact copied.keep r (by intro h; subst r; contradiction) (by intro h; subst r; contradiction)
      (by intro h; subst r; contradiction) (by intro h; subst r; contradiction)
  let final := b.setRip (start.place.code + 409#64)
  have p2 := Checksum.rawJump entry copied.pc copied.live copied.cells
  rw [aSource, aDest] at p1
  have scratch := entry.mutableValid (region := start.place.scratch) (by simp [Placement.mutable])
  have separate := (List.pairwise_cons.mp entry.disjointOwned).1 start.place.outputBytes (by simp)
  have localRead (word : Nat) (fits : word + 8 ≤ 112) :
      final.mem.readSize .q (start.place.frameStart + BitVec.ofNat 64 word) =
        a.mem.readSize .q (start.place.frameStart + BitVec.ofNat 64 word) := by
    apply Mem.readN_congr
    intro i lane
    apply copied.unchanged
    intro write
    have contained := Snappy.GetUncompressedLength.X86_64.containsTrans outWithin write
    have stackByte := laneInRegion scratch (localOwned entry fits (by decide : 0 < 8)) lane
    exact distinctAddresses separate stackByte contained
  refine ⟨final, p0.append (p1.append p2), ⟨rfl, copied.live, copied.cells,
    (ready.values.keep (aFixed.trans bFixed)).stack, ?_, ?_, ?_, ?_⟩, aFixed.trans bFixed, ?_⟩
  · rw [localRead 24 (by decide), prepared.pointerWord, aDest]
  · rw [localRead 32 (by decide), prepared.lengthWord, ready.length, widthActual]
  · rw [widthActual]
    change start.place.outputBytes.contains dest width
    rw [← aDest]
    exact outWithin
  · intro i within
    have fits : i < width := by rwa [widthActual] at within
    have idx : i < (inputPart start.place offset width).length := by rwa [inputPartLength ready.bodyFits]
    change b.mem.read (dest + BitVec.ofNat 64 i) = _
    rw [← aDest, copied.copied i fits, aSource, inputPartByte entry (initialFrame start).cells idx]
    rfl
  · intro address first second outside
    have outsideCopy : ¬(⟨a.regs.rdx, width⟩ : Region).contains address 1 := by rwa [aDest]
    change b.mem.read address = s.mem.read address
    rw [copied.unchanged _ outsideCopy, prepared.memory]
    have keepWord {memory : Mem} {slot : Nat} (fits : slot + 8 ≤ 112)
        (exclude : ¬(localSlot start.place slot 8).contains address 1) (value : Val) :
        (memory.writeSize .q (start.place.frameStart + BitVec.ofNat 64 slot) value).read address =
          memory.read address := by
      have valid := Snappy.GetUncompressedLength.X86_64.validSubregion scratch (localOwned entry fits (by decide : 0 < 8))
      exact storeOutside memory (region := localSlot start.place slot 8) valid
        (by change _ ≤ _ ∧ _ ≤ _; exact ⟨Nat.le_refl _, Nat.le_refl _⟩) value exclude
    rw [keepWord (slot := 32) (by decide) second, keepWord (slot := 24) (by decide) first]

end Snappy.FrameUncompress.X86_64
