import SnappyProofs.CompressBlock.ARM64PayloadFrame
import SnappyProofs.CompressBlock.ARM64Release
import SnappyProofs.CompressBlock.ARM64ShortLiteral

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- A linked ARM64 call with one to sixteen bytes takes the literal-only
route, writes the literal header and its payload, publishes the new
cursor, and returns success. -/
theorem positive_small_call {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (descriptorRead : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (lengthRead : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (cursorRead : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (count : Addr) (input output : Addr)
    (countValue : s.mem.read64 (s.readReg64 .x0 + 8#64) = count)
    (inputValue : s.mem.read64 (s.readReg64 .x0) = input)
    (outputValue : s.mem.read64 (s.readReg64 .x2) = output)
    (positive : 0 < count.toNat) (small : count.toNat < 17)
    (tagWrite : s.mem.canWrite output 1 = true)
    (tagOutsideCode : OutsideCode base output)
    (copyGrant : LiteralPayloadAccess base (s.mem.write8 output (tagByte (count - 1))) input
      (output + 1) count.toNat)
    (cursorWrite : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (cursorOutsideCode : ∀ k < 8, OutsideCode base (s.readReg64 .x2 + BitVec.ofNat 64 k)) :
    ∃ final, FetchedSteps base s final ∧ final.readReg64 .x0 = 0 ∧
      final.mem = (literalPayloadMemory (s.mem.write8 output (tagByte (count - 1)))
        input (output + 1) count.toNat).write64 (s.readReg64 .x2) (output + 1 + count) ∧
      final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.status = .Running ∧
      (ReturnOutside base s → ∃ steps log, Invocation base s final steps log ∧ steps ≤ 22 + 6 * count.toNat) ∧
      final.readReg64 .x5 = output + 1 + count := by
  have nonzero : s.mem.read64 (s.readReg64 .x0 + 8#64) ≠ 0 := by
    rw [countValue]
    intro zero
    simp [zero] at positive
  obtain ⟨counted, a, countPC, countMem, startReg, _, countReg, cursorReg, countRun, inputReg, ctxA⟩ :=
    small_literal_count loaded running pc descriptorRead lengthRead cursorRead
      (by rwa [countValue]) nonzero
  rw [countValue] at countReg
  rw [inputValue] at inputReg
  rw [outputValue] at cursorReg
  have countedImage : HasImage base counted.mem := by rw [countMem]; exact loaded
  have countFits : (counted.readReg64 .x16).toNat < 60 := by
    rw [countReg, BitVec.toNat_sub]
    change (2 ^ 64 - 1 + count.toNat) % 2 ^ 64 < 60
    omega
  have tagMem : afterShortTag counted = s.mem.write8 output (tagByte (count - 1)) := by
    unfold afterShortTag
    rw [countMem, cursorReg, countReg]
  have tagImage : HasImage base (afterShortTag counted) := by
    rw [tagMem]
    exact write_byte_preserves_image loaded tagOutsideCode
  obtain ⟨tagged, b, tagPC, taggedMem, shiftedCursor, taggedCount, tagRun, tagInput, tagStart, ctxB⟩ :=
    tag_steps (site := .shortPath) countedImage countRun countPC countFits (by rwa [countMem, cursorReg]) tagImage
  rw [tagMem] at taggedMem
  have taggedImage : HasImage base tagged.mem := by
    rw [taggedMem]
    exact write_byte_preserves_image loaded tagOutsideCode
  obtain ⟨copyReady, c, copyPC, copyMem, copyInput, copyCount, copyOutput, copyRun, ctxC⟩ :=
    literal_payload_setup (site := .shortPath) taggedImage tagRun tagPC
  rw [taggedMem] at copyMem
  rw [tagInput, inputReg, tagStart, startReg] at copyInput
  have srcAddress : copyReady.readReg64 .x17 = input := copyInput.trans (BitVec.add_zero input)
  have restore (x : Addr) : (x - 1) + 1#64 = x := by bv_normalize
  rw [taggedCount, countReg, restore] at copyCount
  rw [shiftedCursor, cursorReg] at copyOutput
  have grant : LiteralPayloadAccess base copyReady.mem (copyReady.readReg64 .x17)
      (copyReady.readReg64 .x5) (copyReady.readReg64 .x16).toNat := by
    rw [copyMem, srcAddress, copyOutput, copyCount]
    exact copyGrant
  obtain ⟨released, d, releasePC, releaseMem, _, advanced, _, releaseRun, ctxD⟩ :=
    literal_payload_steps (site := .shortPath) copyRun copyPC grant
  rw [copyMem, srcAddress, copyOutput, copyCount] at releaseMem
  rw [copyOutput, copyCount] at advanced
  have ctx := ctxA.trans (ctxB.trans (ctxC.trans ctxD))
  have releaseImage : HasImage base released.mem := by
    rw [releaseMem]
    exact payload_final_image copyGrant
  have allowed : released.mem.canWrite (released.readReg64 .x2) 8 = true := by
    rw [releaseMem, ctx.cursor, payload_canWrite]
    exact (SnappyProofs.ARM64Memory.allPerm_eq
      (fun a => SnappyProofs.ARM64Memory.write8_perm s.mem output a (tagByte (count - 1))) _ _ _).trans
      cursorWrite
  have safe : ∀ k < 8, OutsideCode base (released.readReg64 .x2 + BitVec.ofNat 64 k) := by
    rw [ctx.cursor]
    exact cursorOutsideCode
  obtain ⟨final, e, success, finalMem, ret, stack, live, releaseTrace, finalCursor⟩ :=
    release_steps releaseImage releaseRun releasePC allowed safe
  refine ⟨final, a.fetched.append (b.counted.fetched.append (c.counted.fetched.append (d.counted.fetched.append e))),
    success, ?_, ret.trans ctx.link, stack.trans ctx.stack, live, ?_, finalCursor.trans advanced⟩
  · rw [finalMem, releaseMem, ctx.cursor, advanced]
  · intro continuation
    have tailOutside : ReturnOutside base released := by
      intro i
      rw [ctx.link]
      exact continuation i
    obtain ⟨log, tail⟩ := releaseTrace tailOutside
    have body := d.counted
    rw [copyCount] at body
    have path : Within base s released (19 + 6 * count.toNat) :=
      (a.within.append (b.counted.within.append (c.counted.within.append body))).weaken (by omega)
    have ⟨steps, trace, run, limited⟩ := path.prepend continuation tail
    exact ⟨steps, trace, run, by omega⟩

end Snappy.CompressBlock.ARM64
