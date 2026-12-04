import SnappyProofs.FrameUncompress.X86_64LoopCursor
import SnappyProofs.FrameUncompress.X86_64HeaderRows
import SnappyProofs.FrameUncompress.X86_64Dispatch
import SnappyProofs.FrameUncompress.X86_64ChunkBounds

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open EthLib.Base.ByteOrder (ofLE)

def missingIdentifier (used : Nat) (tag : UInt8) : Prop := used = 0 ∧ tag.toNat ≠ 255
instance (used : Nat) (tag : UInt8) : Decidable (missingIdentifier used tag) :=
  inferInstanceAs (Decidable (_ ∧ _))

def reservedTag (tag : UInt8) : Prop := 2 ≤ tag.toNat ∧ tag.toNat < 128
instance (tag : UInt8) : Decidable (reservedTag tag) := inferInstanceAs (Decidable (_ ∧ _))

def envelopeTarget (p : Placement) (used width : Nat) (tag : UInt8) : Val :=
  if missingIdentifier used tag then p.code + 512#64 else
  if reservedTag tag then p.code + 519#64 else
  if p.bytes.size < used + 4 + width then p.code + 540#64 else dispatchTarget p tag

def envelopeEvents (start : Invocation) (used width : Nat) (tag : UInt8) : List (List Access) :=
  (headerEvents start used ++ firstTagTrace start.place used) ++
  if missingIdentifier used tag then [] else reservedEvents start.place ++
  if reservedTag tag then [] else boundsEvents start.place used width ++
  if start.place.bytes.size < used + 4 + width then [] else dispatchEvents start.place tag

structure EnvelopeResult (start : Invocation) (before final : Cpu) (used width : Nat) (tag : UInt8) : Prop where
  pc : final.rip = envelopeTarget start.place used width tag
  live : final.ms = none
  cells : CellFrame start final.mem
  cursor : SameCursor before final
  memory : final.mem = before.mem.writeSize .q (start.place.frameStart + 56#64) (BitVec.ofNat 64 width)
  widthWord : final.mem.readSize .q (start.place.frameStart + 56#64) = BitVec.ofNat 64 width
  widthReg : final.regs.rax = BitVec.ofNat 64 width
  tagReg : final.regs.rcx.toNat = tag.toNat
  pointer : ¬missingIdentifier used tag → ¬reservedTag tag → used + 4 + width ≤ start.place.bytes.size →
    final.regs.rsi = start.place.data + BitVec.ofNat 64 (used + 4)

set_option maxRecDepth 27000 in
set_option maxHeartbeats 16000000 in
theorem replayEnvelope {start : Invocation} (entry : Entry start) {s : Cpu} {used produced : Nat}
    (atHeader : HeaderAt start s used) (values : CursorValues start s used produced)
    {tag low middle high : UInt8} {rest : List UInt8}
    (bytes : remaining start.place.bytes used = tag :: low :: middle :: high :: rest) :
    ∃ final, Path start.place.code (envelopeEvents start used (ofLE #v[low, middle, high]) tag) s final ∧
      EnvelopeResult start s final used (ofLE #v[low, middle, high]) tag := by
  let width := ofLE #v[low, middle, high]
  obtain ⟨a, p0, header⟩ := replayHeader entry atHeader bytes
  have widthEq : a.regs.rax = BitVec.ofNat 64 width := by
    apply BitVec.eq_of_toNat_eq
    have widthNat : a.regs.rax.toNat = width := header.width
    rw [BitVec.toNat_ofNat, ← widthNat, Nat.mod_eq_of_lt a.regs.rax.isLt]
  have aFixed := SameCursor.header header.regs
  have aValues := values.keep aFixed
  have memWord : a.mem = s.mem.writeSize .q (start.place.frameStart + 56#64) (BitVec.ofNat 64 width) := by
    rw [header.written, widthEq]
  have sizeWord : a.mem.readSize .q (start.place.frameStart + 56#64) = BitVec.ofNat 64 width :=
    header.saved.trans widthEq
  obtain ⟨b, p1, bLive, bRegs, bMem, bPC⟩ :=
    firstTagReplay entry header.pc header.live header.memory aValues.consumed header.tag
  have bCells : CellFrame start b.mem := bMem.symm ▸ header.memory
  have bFixed := aFixed.trans (SameCursor.regs bRegs)
  have bTag : b.regs.rcx.toNat = tag.toNat := by rw [bRegs]; exact header.tag
  have bWidth : b.regs.rax = BitVec.ofNat 64 width := by rw [bRegs]; exact widthEq
  have done1 := p0.append p1
  by_cases missing : missingIdentifier used tag
  · rw [ite_eq_left (show used = 0 ∧ tag.toNat ≠ 255 from missing)] at bPC
    refine ⟨b, ?_, ⟨?_, bLive, bCells, bFixed, bMem.trans memWord, ?_, bWidth, bTag,
      fun allowed _ _ => False.elim (allowed missing)⟩⟩
    · simpa [envelopeEvents, missing] using done1
    · simpa [envelopeTarget, missing] using bPC
    · rw [bMem, sizeWord]
  have acceptedFirst : b.rip = start.place.code + 121#64 := by
    rw [bPC, ite_eq_right (show ¬(used = 0 ∧ tag.toNat ≠ 255) from missing)]
  obtain ⟨c, p2, cLive, cMem, cPC, cKeep⟩ := reservedReplay entry acceptedFirst bLive bCells bTag
  have cCells : CellFrame start c.mem := cMem.symm ▸ bCells
  have cFixed := bFixed.trans (SameCursor.ofVolatile .rdx rfl cKeep)
  have cValues := values.keep cFixed
  have cTag : c.regs.rcx.toNat = tag.toNat := by
    rw [show c.regs.rcx = b.regs.rcx from cKeep .rcx (by decide), bTag]
  have cWidth : c.regs.rax = BitVec.ofNat 64 width :=
    (show c.regs.rax = b.regs.rax from cKeep .rax (by decide)).trans bWidth
  have cWidthNat : c.regs.rax.toNat = width :=
    (congrArg BitVec.toNat (show c.regs.rax = a.regs.rax from
      (cKeep .rax (by decide)).trans (congrArg Regs.rax bRegs))).trans header.width
  have done2 := done1.append p2
  by_cases reserved : reservedTag tag
  · have fail : c.rip = start.place.code + 519#64 := by
      rw [cPC, ite_eq_left (show 2 ≤ tag.toNat ∧ tag.toNat < 128 from reserved)]
    refine ⟨c, ?_, ⟨?_, cLive, cCells, cFixed, (cMem.trans bMem).trans memWord, ?_, cWidth, cTag,
      fun _ allowed _ => False.elim (allowed reserved)⟩⟩
    · simpa [envelopeEvents, missing, reserved, List.append_assoc] using done2
    · simpa [envelopeTarget, missing, reserved] using fail
    · rw [cMem, bMem, sizeWord]
  have acceptedTag : c.rip = start.place.code + 133#64 := by
    rw [cPC, ite_eq_right (show ¬(2 ≤ tag.toNat ∧ tag.toNat < 128) from reserved)]
  obtain ⟨d, p3, body⟩ := chunkBoundsReplay entry
    ⟨acceptedTag, cLive, cCells, cWidthNat, cValues.size, cValues.data, cValues.consumed, cValues.usedWord, atHeader.fits⟩
  have dCells : CellFrame start d.mem := body.memory.symm ▸ cCells
  have dFixed : SameCursor c d := by
    intro r fixed
    exact body.keep r (by intro eq; subst r; contradiction) (by intro eq; subst r; contradiction)
  have dTag : d.regs.rcx.toNat = tag.toNat := by
    rw [show d.regs.rcx = c.regs.rcx from body.keep .rcx (by decide) (by decide), cTag]
  have dWidth : d.regs.rax = BitVec.ofNat 64 width :=
    (show d.regs.rax = c.regs.rax from body.keep .rax (by decide) (by decide)).trans cWidth
  have done3 := done2.append p3
  by_cases past : start.place.bytes.size < used + 4 + width
  · have fail : d.rip = start.place.code + 540#64 := by rw [body.pc, ite_eq_left past]
    have pastBody : start.place.bytes.size < used + 4 + ofLE #v[low, middle, high] := past
    refine ⟨d, ?_, ⟨?_, body.live, dCells, cFixed.trans dFixed, ?_, ?_, dWidth, dTag,
      fun _ _ fits => False.elim (by omega)⟩⟩
    · simpa [envelopeEvents, missing, reserved, pastBody, List.append_assoc] using done3
    · simpa [envelopeTarget, missing, reserved, pastBody] using fail
    · rw [body.memory, cMem, bMem, memWord]
    · rw [body.memory, cMem, bMem, sizeWord]
  have dPC : d.rip = start.place.code + 157#64 := by rw [body.pc, ite_eq_right past]
  have bodyFits : ¬start.place.bytes.size < used + 4 + ofLE #v[low, middle, high] := past
  obtain ⟨final, p4, pc, live, mem, regs⟩ := dispatchReplay entry dPC body.live dCells dTag
  refine ⟨final, ?_, ⟨?_, live, mem.symm ▸ dCells, cFixed.trans (dFixed.trans (SameCursor.regs regs)),
    ?_, ?_, by rw [regs]; exact dWidth, by rw [regs]; exact dTag, fun _ _ fits => ?_⟩⟩
  · simpa [envelopeEvents, missing, reserved, bodyFits, List.append_assoc] using done3.append p4
  · simpa [envelopeTarget, missing, reserved, bodyFits] using pc
  · rw [mem, body.memory, cMem, bMem, memWord]
  · rw [mem, body.memory, cMem, bMem, sizeWord]
  · rw [regs]
    exact body.payload fits

end Snappy.FrameUncompress.X86_64
