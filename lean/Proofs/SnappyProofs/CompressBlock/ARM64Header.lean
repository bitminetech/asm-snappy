import SnappyProofs.CompressBlock.ARM64LiteralStart
import SnappyProofs.CompressBlock.ARM64ShortLiteral
import SnappyProofs.CompressBlock.ARM64LongLiteral

namespace Snappy.CompressBlock.ARM64
open Arm64

private theorem regSame {s st : State} (regs : st.regs = s.regs) (i : BitVec 5) :
    st.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp only [State.readReg64, regs]

def literalHeaderMemory (m : Memory) (dst countMinusOne : Addr) : Memory :=
  if countMinusOne.toNat < 60 then m.write8 dst (tagByte countMinusOne)
  else longLiteralMem m dst countMinusOne

def literalHeaderSize (countMinusOne : Addr) : Addr :=
  if countMinusOne.toNat < 60 then 1 else if countMinusOne.toNat < 256 then 2 else 3

structure LiteralHeaderAccess (base : Addr) (m : Memory) (dst countMinusOne : Addr) : Prop where
  tag : m.canWrite dst 1 = true
  digits : m.canWrite (dst + 1) (if countMinusOne.toNat < 256 then 1 else 2) = true
  codeTag : OutsideCode base dst
  codeNext : OutsideCode base (dst + 1)

/-- All linked literal sites retire the full header path with the
computed memory bytes and hand the exact payload count to setup. -/
theorem literal_header_steps (site : LiteralSite) {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = site.pc base 0)
    (grant : LiteralHeaderAccess base s.mem (s.readReg64 .x5) (s.readReg64 .x10 - s.readReg64 .x9 - 1)) :
    ∃ st, EmitWithin base s st 10 ∧ st.pc = site.pc base 16 ∧ st.status = .Running ∧
      st.mem = literalHeaderMemory s.mem (s.readReg64 .x5) (s.readReg64 .x10 - s.readReg64 .x9 - 1) ∧
      st.readReg64 .x5 = s.readReg64 .x5 + literalHeaderSize (s.readReg64 .x10 - s.readReg64 .x9 - 1) ∧
      st.readReg64 .x16 = s.readReg64 .x10 - s.readReg64 .x9 - 1 ∧
      st.readReg64 .x3 = s.readReg64 .x3 ∧ st.readReg64 .x9 = s.readReg64 .x9 := by
  let length := s.readReg64 .x10 - s.readReg64 .x9 - 1
  obtain ⟨counted, count, countPC, countMem, countRun, countedLength, countedSrc, countedDst,
    countedStart, _⟩ := literal_start site loaded running pc
  have countImage : HasImage base counted.mem := by rwa [countMem]
  by_cases short : length.toNat < 60
  · have tagImage : HasImage base (afterShortTag counted) := by
      unfold afterShortTag
      rw [countMem, countedDst, countedLength]
      exact write_byte_preserves_image loaded grant.codeTag
    obtain ⟨st, tag, tagPC, tagMem, tagCursor, tagLen, tagRun, tagSrc, tagStart, _⟩ :=
      tag_steps (site := site) countImage countRun countPC (by rwa [countedLength])
        (by rw [countMem, countedDst]; exact grant.tag) tagImage
    refine ⟨st, (count.append tag).within.weaken (by decide), tagPC, tagRun, ?_, ?_,
      tagLen.trans countedLength, tagSrc.trans countedSrc, tagStart.trans countedStart⟩
    · rw [tagMem]
      unfold afterShortTag literalHeaderMemory
      rw [countMem, countedDst, countedLength, ite_eq_left short]
    · rw [tagCursor, countedDst]
      unfold literalHeaderSize
      rw [ite_eq_left short]
  · obtain ⟨widthSite, wider, widthMem, widthRegs, widthRun, widthPC⟩ :=
      literal_width_guard site countImage countRun countPC
    have widthImage : HasImage base widthSite.mem := by rw [widthMem, countMem]; exact loaded
    have atWidth : widthSite.pc = site.pc base 7 := by
      have bound : 60 ≤ (counted.readReg64 .x16).toNat := by rw [countedLength]; change 60 ≤ length.toNat; omega
      rw [widthPC, ite_eq_left bound]
    obtain ⟨digitSite, decideWidth, digitMem, digitRegs, digitRun, digitPC⟩ :=
      long_literal_width site widthImage widthRun atWidth
    have frame := digitRegs.trans widthRegs
    have inputBase : digitSite.readReg64 .x3 = s.readReg64 .x3 :=
      (regSame frame _).trans countedSrc
    have start : digitSite.readReg64 .x9 = s.readReg64 .x9 :=
      (regSame frame _).trans countedStart
    have dst : digitSite.readReg64 .x5 = s.readReg64 .x5 :=
      (regSame frame _).trans countedDst
    have value : digitSite.readReg64 .x16 = length := (regSame frame _).trans countedLength
    have digitMemEq := digitMem.trans (widthMem.trans countMem)
    have digitImage : HasImage base digitSite.mem := by rwa [digitMemEq]
    have writable : digitSite.mem.canWrite (digitSite.readReg64 .x5) 1 = true := by
      rw [digitMemEq, dst]
      exact grant.tag
    have code0 : OutsideCode base (digitSite.readReg64 .x5) := by rw [dst]; exact grant.codeTag
    have code1 : OutsideCode base (digitSite.readReg64 .x5 + 1) := by rw [dst]; exact grant.codeNext
    by_cases medium : length.toNat < 256
    · have digPC : digitSite.pc = site.pc base 9 := by
        rw [digitPC, show widthSite.readReg64 .x16 = length from
          (regSame widthRegs _).trans countedLength, ite_eq_right (Nat.not_le_of_gt medium)]
      have mode : false = decide (256 ≤ (digitSite.readReg64 .x16).toNat) := by
        rw [value, decide_eq_false (Nat.not_le_of_gt medium)]
      have grant1 : digitSite.mem.canWrite (digitSite.readReg64 .x5 + 1) 1 = true := by
        rw [digitMemEq, dst]
        have perm := grant.digits
        exact (by rw [ite_eq_left medium] at perm; exact perm)
      obtain ⟨final, emit, finalPC, live, finalMem, cursor, finalLen, finalStart, finalBase⟩ :=
        long_literal_stores site false digitImage digitRun digPC mode writable grant1 code0 code1
      refine ⟨final, count.within.append (wider.within.append (decideWidth.within.append emit)),
        finalPC, live, ?_, ?_, finalLen.trans value, finalBase.trans inputBase, finalStart.trans start⟩
      · rw [finalMem, digitMemEq, dst, value]
        unfold literalHeaderMemory
        rw [ite_eq_right short]
      · rw [cursor, dst]
        unfold literalHeaderSize
        rw [ite_eq_right short, ite_eq_left medium, BitVec.add_assoc]
        rfl
    · have digPC : digitSite.pc = site.pc base 13 := by
        rw [digitPC, show widthSite.readReg64 .x16 = length from
          (regSame widthRegs _).trans countedLength, ite_eq_left (Nat.le_of_not_gt medium)]
      have mode : true = decide (256 ≤ (digitSite.readReg64 .x16).toNat) := by
        rw [value, decide_eq_true (Nat.le_of_not_gt medium)]
      have grant2 : digitSite.mem.canWrite (digitSite.readReg64 .x5 + 1) 2 = true := by
        rw [digitMemEq, dst]
        have perm := grant.digits
        exact (by rw [ite_eq_right medium] at perm; exact perm)
      obtain ⟨final, emit, finalPC, live, finalMem, cursor, finalLen, finalStart, finalBase⟩ :=
        long_literal_stores site true digitImage digitRun digPC mode writable grant2 code0 code1
      refine ⟨final, count.within.append (wider.within.append (decideWidth.within.append emit)),
        finalPC, live, ?_, ?_, finalLen.trans value, finalBase.trans inputBase, finalStart.trans start⟩
      · rw [finalMem, digitMemEq, dst, value]
        unfold literalHeaderMemory
        rw [ite_eq_right short]
      · rw [cursor, dst]
        unfold literalHeaderSize
        rw [ite_eq_right short, ite_eq_right medium, BitVec.add_assoc]
        rfl

end Snappy.CompressBlock.ARM64
