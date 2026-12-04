import SnappyProofs.FrameUncompress.X86_64RawLoop

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region)

set_option maxRecDepth 25000 in
theorem copySourceMapped {start : Invocation} (entry : Entry start) :
    start.place.framedBytes.base.toNat + start.place.framedBytes.size ≤ 2 ^ 47 :=
  entry.mapped _ (List.mem_append_left _ (List.mem_append_right _ (by simp [Placement.borrowed])))

set_option maxRecDepth 25000 in
theorem copyTargetMapped {start : Invocation} (entry : Entry start) :
    start.place.outputBytes.base.toNat + start.place.outputBytes.size ≤ 2 ^ 47 :=
  entry.mapped _ (List.mem_append_right _ (by simp [Placement.mutable]))

private theorem shiftNat {region : Region} {base : Val} {size skip : Nat}
    (limits : region.base.toNat + region.size ≤ 2 ^ 47)
    (covered : region.contains base size) (boundary : skip ≤ size) :
    (base + BitVec.ofNat 64 skip).toNat = base.toNat + skip := by
  have room := covered.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : skip < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + skip < 2 ^ 64)]

theorem copyRegionPrefix {region : Region} {base : Val} {size width : Nat}
    (covered : region.contains base size) (fits : width ≤ size) : region.contains base width :=
  ⟨covered.1, Nat.le_trans (Nat.add_le_add_left fits _) covered.2⟩

theorem copyRegionTail {region : Region} {base : Val} {size skip : Nat}
    (limits : region.base.toNat + region.size ≤ 2 ^ 47)
    (covered : region.contains base size) (boundary : skip ≤ size) :
    region.contains (base + BitVec.ofNat 64 skip) (size - skip) := by
  have lower := covered.1
  have upper := covered.2
  change region.base.toNat ≤ (base + BitVec.ofNat 64 skip).toNat ∧
    (base + BitVec.ofNat 64 skip).toNat + (size - skip) ≤ region.base.toNat + region.size
  rw [shiftNat limits covered boundary]
  omega

def rawCopyEvents (p : Placement) (source dest : Val) (n : Nat) : List (List Access) :=
  CopyWidth.word.loopEvents p source dest (n / 8) ++
  CopyWidth.byte.loopEvents p (source + BitVec.ofNat 64 (8 * (n / 8))) (dest + BitVec.ofNat 64 (8 * (n / 8))) (n % 8)

structure RawCopyResult (start : Invocation) (s final : Cpu) (n : Nat) : Prop where
  pc : final.rip = start.place.code + 297#64
  live : final.ms = none
  cells : CellFrame start final.mem
  copied : ∀ i < n, final.mem.read (s.regs.rdx + BitVec.ofNat 64 i) =
    start.cpu.mem.read (s.regs.rsi + BitVec.ofNat 64 i)
  unchanged : ∀ a, ¬(⟨s.regs.rdx, n⟩ : Region).contains a 1 → final.mem.read a = s.mem.read a
  keep : ∀ r : GPR, r ≠ .rax → r ≠ .rsi → r ≠ .rdx → r ≠ .rdi → final.regs.get r = s.regs.get r

set_option maxRecDepth 25000 in
set_option maxHeartbeats 15000000 in
theorem replayRawCopy {start : Invocation} (entry : Entry start) {s : Cpu} {n : Nat}
    (pc : s.rip = start.place.code + 250#64) (live : s.ms = none) (cells : CellFrame start s.mem)
    (count : s.regs.rdi.toNat = n) (source : start.place.framedBytes.contains s.regs.rsi n)
    (dest : start.place.outputBytes.contains s.regs.rdx n) :
    ∃ final, Path start.place.code (rawCopyEvents start.place s.regs.rsi s.regs.rdx n) s final ∧
      RawCopyResult start s final n := by
  let words := 8 * (n / 8)
  let tail := n % 8
  have split : words + tail = n := by
    change 8 * (n / 8) + n % 8 = n
    omega
  have boundary : words ≤ n := by omega
  have tailSize : n - words = tail := by omega
  have fit : tail < 8 := Nat.mod_lt _ (by decide)
  have head : CopyLoopInput start s .word (n / 8) tail :=
    ⟨pc, live, cells, count.trans split.symm, fit, copyRegionPrefix source boundary, copyRegionPrefix dest boundary⟩
  obtain ⟨middle, front, first⟩ := replayCopyLoop entry .word tail head
  have srcMiddle : middle.regs.rsi = s.regs.rsi + BitVec.ofNat 64 words := first.source
  have dstMiddle : middle.regs.rdx = s.regs.rdx + BitVec.ofNat 64 words := first.destination
  have small : CopyLoopInput start middle .byte tail 0 := by
    refine ⟨first.pc, first.live, first.cells, ?_, by decide, ?_, ?_⟩
    · change middle.regs.rdi.toNat = 1 * tail + 0
      simpa using first.remaining
    · rw [srcMiddle]
      have after := copyRegionTail (copySourceMapped entry) source boundary
      change start.place.framedBytes.contains (s.regs.rsi + BitVec.ofNat 64 words) (1 * tail)
      simpa only [tailSize, Nat.one_mul] using after
    · rw [dstMiddle]
      have after := copyRegionTail (copyTargetMapped entry) dest boundary
      change start.place.outputBytes.contains (s.regs.rdx + BitVec.ofNat 64 words) (1 * tail)
      simpa only [tailSize, Nat.one_mul] using after
  obtain ⟨final, back, last⟩ := replayCopyLoop entry .byte 0 small
  have dstNat : middle.regs.rdx.toNat = s.regs.rdx.toNat + words := by
    rw [dstMiddle]
    exact shiftNat (copyTargetMapped entry) dest boundary
  have trace : Path start.place.code (rawCopyEvents start.place s.regs.rsi s.regs.rdx n) s final := by
    rw [srcMiddle, dstMiddle] at back
    exact front.append back
  refine ⟨final, trace, ⟨last.pc, last.live, last.cells, ?_, ?_, ?_⟩⟩
  · intro i within
    by_cases inWords : i < words
    · have earlier : ¬(⟨middle.regs.rdx, CopyWidth.byte.size.bytes * tail⟩ : Region).contains
          (s.regs.rdx + BitVec.ofNat 64 i) 1 := by
        intro overlap
        have tooEarly := overlap.1
        change middle.regs.rdx.toNat ≤ (s.regs.rdx + BitVec.ofNat 64 i).toNat at tooEarly
        rw [dstNat, shiftNat (copyTargetMapped entry) dest (by omega)] at tooEarly
        omega
      rw [last.unchanged _ earlier]
      exact first.contents i inWords
    · have fitted : i - words < CopyWidth.byte.size.bytes * tail := by change i - words < 1 * tail; omega
      have eq := last.contents (i - words) fitted
      rw [srcMiddle, dstMiddle, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
        show words + (i - words) = i by omega] at eq
      exact eq
  · intro address outside
    have outsideFirst : ¬(⟨s.regs.rdx, CopyWidth.word.size.bytes * (n / 8)⟩ : Region).contains address 1 := by
      intro h
      apply outside
      refine ⟨h.1, ?_⟩
      have e := h.2
      change address.toNat + 1 ≤ s.regs.rdx.toNat + words at e
      change address.toNat + 1 ≤ s.regs.rdx.toNat + n
      omega
    have outsideLast : ¬(⟨middle.regs.rdx, CopyWidth.byte.size.bytes * tail⟩ : Region).contains address 1 := by
      intro h
      apply outside
      obtain ⟨lower, upper⟩ := h
      change middle.regs.rdx.toNat ≤ address.toNat at lower
      change address.toNat + 1 ≤ middle.regs.rdx.toNat + 1 * tail at upper
      rw [dstNat] at lower upper
      change s.regs.rdx.toNat ≤ address.toNat ∧ address.toNat + 1 ≤ s.regs.rdx.toNat + n
      omega
    exact (last.unchanged _ outsideLast).trans (first.unchanged _ outsideFirst)
  · intro r a b c d
    exact (last.keep r a b c d).trans (first.keep r a b c d)

end Snappy.FrameUncompress.X86_64
