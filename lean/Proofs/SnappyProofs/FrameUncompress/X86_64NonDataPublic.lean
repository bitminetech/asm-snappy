import SnappyProofs.FrameUncompress.X86_64DataStart
import SnappyProofs.FrameUncompress.X86_64Refuse
import SnappyProofs.FrameUncompress.X86_64Identifier
import SnappyProofs.FrameUncompress.X86_64AdvanceChunk

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open EthLib.Networking.Snappy (streamIdentifier)

def identifierPublicRows (p : Placement) (used width : Nat) : List (List Access) :=
  let source := p.data + BitVec.ofNat 64 (used + 4)
  [fetchEvent p.code 438 4, fetchEvent p.code 442 2] ++
    if width = 6 then
      [fetchEvent p.code 444 6 ++ [⟨.read, source, 4⟩], fetchEvent p.code 450 2] ++
      if payloadChecksum p (used + 4) = 0x50614e73#32 then
        [fetchEvent p.code 452 6 ++ [⟨.read, source + 4#64, 2⟩], fetchEvent p.code 458 2] else []
    else []

theorem identifierEventsFromInput {start : Invocation} (entry : Entry start) {s : Cpu}
    {used width : Nat} (memory : CellFrame start s.mem)
    (widthValue : s.regs.rax.toNat = width)
    (payload : s.regs.rsi = start.place.data + BitVec.ofNat 64 (used + 4))
    (inside : used + 4 + width ≤ start.place.bytes.size) :
    identifierEvents start.place s = identifierPublicRows start.place used width := by
  have length : s.regs.rax = 6#64 ↔ width = 6 := by
    constructor
    · intro rax
      rw [← widthValue, rax]
      rfl
    · intro literal
      apply BitVec.eq_of_toNat_eq
      rw [widthValue, literal]
      rfl
  dsimp only [identifierEvents, identifierPublicRows]
  by_cases wide : width = 6
  · rw [ite_eq_left wide, ite_eq_left (length.mpr wide), payload]
    have low : s.mem.readSize .d (start.place.data + BitVec.ofNat 64 (used + 4)) =
        (payloadChecksum start.place (used + 4)).zeroExtend 64 :=
      checksumWordAt entry memory (by omega)
    rw [low]
    have cmp : (payloadChecksum start.place (used + 4)).zeroExtend 64 = 0x50614e73#64 ↔
        payloadChecksum start.place (used + 4) = 0x50614e73#32 := by
      constructor
      · intro equal
        apply BitVec.eq_of_toNat_eq
        have nat := congrArg BitVec.toNat equal
        rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] at nat
        change (payloadChecksum start.place (used + 4)).toNat = 1348554355 at nat ⊢
        exact nat
      · intro equal
        rw [equal]
        rfl
    simp only [cmp]
  · rw [ite_eq_right wide, ite_eq_right (fun rax => wide (length.mp rax))]

def NonDataSchedule (start : Invocation) (tag : UInt8) (used width : Nat)
    (trace : List (List Access)) : Prop :=
  trace =
    if tag.toNat = 255 then identifierPublicRows start.place used width ++
      (if inputPart start.place (used + 4) width = streamIdentifier.drop 4 then advanceChunkEvents start.place
       else refusalEvents start.place.code .identifier)
    else advanceChunkEvents start.place

theorem nonDataPublic {left right : Invocation} (same : left.place = right.place)
    {tag : UInt8} {used width : Nat} {first second : List (List Access)}
    (one : NonDataSchedule left tag used width first) (two : NonDataSchedule right tag used width second) :
    first = second := by
  unfold NonDataSchedule at one two
  rw [one, two, same]

end Snappy.FrameUncompress.X86_64
