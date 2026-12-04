import SnappyProofs.FrameUncompress.RISCV64HeaderValue
import SnappyProofs.FrameUncompress.RISCV64LocalControl

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event containsOffset site)

theorem slliRow {start : Invocation} (entry : Entry start) (before : Cursor start) {offset : Nat}
    (dest : Reg) (shift : BitVec 6) (row : AtRow offset 2 (.C_SLLI (shift, .Regidx dest)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 2) before.machine after.machine ∧
      after.cpu = (before.cpu.put dest (before.cpu.reg dest <<< shift.toNat)).advance 2 ∧ after.memory = before.memory := by
  have native : RegisterRetires before.machine 2 (.C_SLLI (shift, .Regidx dest))
      ((before.cpu.put dest (before.cpu.reg dest <<< shift.toNat)).advance 2) := by
    apply retire_expanded_register_write before.machine before.cpu before.registers 2 _
      (.SHIFTIOP (shift, .Regidx dest, .Regidx dest, .SLLI))
    · rfl
    · exact run_SHIFTIOP _ before.cpu (before.registers.next (before.cpu.advance 2).pc) dest dest shift .SLLI
  exact registerRow entry before row pc native rfl

theorem orRow {start : Invocation} (entry : Entry start) (before : Cursor start) {offset : Nat}
    (dest left right : Reg) (row : AtRow offset 4 (.RTYPE (.Regidx right, .Regidx left, .Regidx dest, .OR)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 4) before.machine after.machine ∧
      after.cpu = (before.cpu.put dest (before.cpu.reg left ||| before.cpu.reg right)).advance 4 ∧ after.memory = before.memory := by
  have native : RegisterRetires before.machine 4 (.RTYPE (.Regidx right, .Regidx left, .Regidx dest, .OR))
      ((before.cpu.put dest (before.cpu.reg left ||| before.cpu.reg right)).advance 4) := by
    apply retire_register_write _ _ before.registers
    exact run_RTYPE _ before.cpu (before.registers.next (before.cpu.advance 4).pc) dest left right .OR
  exact registerRow entry before row pc native rfl

private theorem headerRows :
    AtRow 80 4 (.LOAD (0, .Regidx 7, .Regidx 28, true, 1)) ∧
    AtRow 84 4 (.LOAD (1, .Regidx 7, .Regidx 24, true, 1)) ∧
    AtRow 88 4 (.LOAD (2, .Regidx 7, .Regidx 5, true, 1)) ∧
    AtRow 92 2 (.C_SLLI (8, .Regidx 5)) ∧
    AtRow 94 4 (.RTYPE (.Regidx 5, .Regidx 24, .Regidx 24, .OR)) ∧
    AtRow 98 4 (.LOAD (3, .Regidx 7, .Regidx 5, true, 1)) ∧
    AtRow 102 2 (.C_SLLI (16, .Regidx 5)) ∧
    AtRow 104 4 (.RTYPE (.Regidx 5, .Regidx 24, .Regidx 24, .OR)) := by
  repeat' apply And.intro
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

def headerEvents (p : Placement) (used : Nat) : List Event :=
  [site p.code 80 4 [⟨.read, p.data + BitVec.ofNat 64 used, 1⟩],
    site p.code 84 4 [⟨.read, p.data + BitVec.ofNat 64 (used + 1), 1⟩],
    site p.code 88 4 [⟨.read, p.data + BitVec.ofNat 64 (used + 2), 1⟩],
    site p.code 92 2, site p.code 94 4,
    site p.code 98 4 [⟨.read, p.data + BitVec.ofNat 64 (used + 3), 1⟩],
    site p.code 102 2, site p.code 104 4]

theorem headerByte {start : Invocation} (entry : Entry start) (before : Cursor start) {offset used i : Nat}
    (r : Reg) (row : AtRow offset 4 (.LOAD (BitVec.ofNat 12 i, .Regidx 7, .Regidx r, true, 1)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (pointer : before.cpu.reg 7 = start.place.data + BitVec.ofNat 64 used)
    (lane : i < 4) (fits : used + i < start.place.bytes.size) :
    ∃ after : Cursor start, Retires start.place.code
      (site start.place.code offset 4 [⟨.read, start.place.data + BitVec.ofNat 64 (used + i), 1⟩])
      before.machine after.machine ∧
      after.cpu = (before.cpu.put r (laneWord (start.place.bytes[used + i]'fits))).advance 4 ∧
      after.memory = before.memory := by
  have src : start.place.encoded ∈ start.place.borrowed := by simp [Placement.borrowed]
  have mapped := entry.mapped _ (List.mem_append_left _ (List.mem_append_right _ src))
  have owns : Within (start.place.borrowed ++ start.place.mutable)
      (start.place.data + BitVec.ofNat 64 (used + i)) 1 :=
    ⟨_, List.mem_append_left _ src, containsOffset mapped (by change used + i + 1 ≤ start.place.bytes.size; omega)
      (by decide)⟩
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have imm : (BitVec.ofNat 12 i).signExtend 64 = BitVec.ofNat 64 i := by
    rcases choices with v | v | v | v <;> rw [v] <;> decide +kernel
  have loc : before.cpu.reg 7 + (BitVec.ofNat 12 i).signExtend 64 =
      start.place.data + BitVec.ofNat 64 (used + i) := by
    rw [pointer, imm, BitVec.add_assoc, BitVec.ofNat_add]
  obtain ⟨after, read, effect, unchanged⟩ := byteRow entry before 7 r (BitVec.ofNat 12 i) row pc _ loc owns
  rw [sourceByte entry before _ fits] at effect
  exact ⟨after, read, effect, unchanged⟩

private theorem advanceReg (s : CPU) (width : Nat) (r : Reg) : (s.advance width).reg r = s.reg r := rfl

structure HeaderParsed (start : Invocation) (before after : CPU) (tag low middle high : UInt8) : Prop where
  pc : after.pc = start.place.code + 108#64
  tag : after.reg 28 = laneWord tag
  width : after.reg 24 = widthWord low middle high
  preserved : ∀ r : Reg, r ≠ 5 → r ≠ 24 → r ≠ 28 → after.reg r = before.reg r

structure HeaderAt (start : Invocation) (cursor : Cursor start) (used : Nat) : Prop where
  pc : cursor.cpu.pc = start.place.code + 80#64
  pointer : cursor.cpu.reg 7 = start.place.data + BitVec.ofNat 64 used
  fits : used + 4 ≤ start.place.bytes.size

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem replayHeader {start : Invocation} (entry : Entry start) (before : Cursor start) {used : Nat}
    (ready : HeaderAt start before used) {tag low middle high : UInt8}
    (tagAt : start.place.bytes[used]'(by have := ready.fits; omega) = tag)
    (lowAt : start.place.bytes[used + 1]'(by have := ready.fits; omega) = low)
    (middleAt : start.place.bytes[used + 2]'(by have := ready.fits; omega) = middle)
    (highAt : start.place.bytes[used + 3]'(by have := ready.fits; omega) = high) :
    ∃ final : Cursor start, Path start.place.code (headerEvents start.place used) before.machine final.machine ∧
      HeaderParsed start before.cpu final.cpu tag low middle high ∧ final.memory = before.memory := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := headerRows
  have fits := ready.fits
  obtain ⟨a, p0, aCpu, aMem⟩ := headerByte entry before (i := 0) 28 r0 ready.pc ready.pointer (by decide) (by omega)
  simp only [Nat.add_zero] at p0 aCpu
  rw [tagAt] at aCpu
  have aPC : a.cpu.pc = start.place.code + 84#64 :=
    advancedPC (offset := 80) (width := 4) ready.pc (congrArg CPU.pc aCpu)
  have aPtr : a.cpu.reg 7 = start.place.data + BitVec.ofNat 64 used := by
    rw [aCpu]
    exact ready.pointer
  obtain ⟨b, p1, bCpu, bMem⟩ := headerByte entry a (i := 1) 24 r1 aPC aPtr (by decide) (by omega)
  rw [lowAt] at bCpu
  have bPC : b.cpu.pc = start.place.code + 88#64 :=
    advancedPC (offset := 84) (width := 4) aPC (congrArg CPU.pc bCpu)
  have bPtr : b.cpu.reg 7 = start.place.data + BitVec.ofNat 64 used := by
    rw [bCpu]
    exact aPtr
  obtain ⟨c, p2, cCpu, cMem⟩ := headerByte entry b (i := 2) 5 r2 bPC bPtr (by decide) (by omega)
  rw [middleAt] at cCpu
  have cPC : c.cpu.pc = start.place.code + 92#64 :=
    advancedPC (offset := 88) (width := 4) bPC (congrArg CPU.pc cCpu)
  obtain ⟨d, p3, dCpu, dMem⟩ := slliRow entry c 5 8 r3 cPC
  have dPC : d.cpu.pc = start.place.code + 94#64 :=
    advancedPC (offset := 92) (width := 2) cPC (congrArg CPU.pc dCpu)
  obtain ⟨e, p4, eCpu, eMem⟩ := orRow entry d 24 24 5 r4 dPC
  have ePC : e.cpu.pc = start.place.code + 98#64 :=
    advancedPC (offset := 94) (width := 4) dPC (congrArg CPU.pc eCpu)
  have ePtr : e.cpu.reg 7 = start.place.data + BitVec.ofNat 64 used := by
    rw [eCpu, dCpu, cCpu]
    exact bPtr
  obtain ⟨f, p5, fCpu, fMem⟩ := headerByte entry e (i := 3) 5 r5 ePC ePtr (by decide) (by omega)
  rw [highAt] at fCpu
  have fPC : f.cpu.pc = start.place.code + 102#64 :=
    advancedPC (offset := 98) (width := 4) ePC (congrArg CPU.pc fCpu)
  obtain ⟨g, p6, gCpu, gMem⟩ := slliRow entry f 5 16 r6 fPC
  have gPC : g.cpu.pc = start.place.code + 104#64 :=
    advancedPC (offset := 102) (width := 2) fPC (congrArg CPU.pc gCpu)
  obtain ⟨h, p7, hCpu, hMem⟩ := orRow entry g 24 24 5 r7 gPC
  have hPC : h.cpu.pc = start.place.code + 108#64 :=
    advancedPC (offset := 104) (width := 4) gPC (congrArg CPU.pc hCpu)
  have last := hMem.trans (gMem.trans (fMem.trans (eMem.trans (dMem.trans (cMem.trans (bMem.trans aMem))))))
  have path : Path start.place.code (headerEvents start.place used) before.machine h.machine :=
    Path.step p0 (Path.step p1 (Path.step p2 (Path.step p3 (Path.step p4 (Path.step p5 (Path.step p6 (Path.step p7 (Path.done _))))))))
  refine ⟨h, path, ⟨hPC, ?_, ?_, ?_⟩, last⟩
  · rw [hCpu, gCpu, fCpu, eCpu, dCpu, cCpu, bCpu, aCpu]
    rfl
  · rw [hCpu, gCpu, fCpu, eCpu, dCpu, cCpu, bCpu]
    rfl
  · intro r temporary width tagReg
    by_cases zero : r = 0
    · rw [zero, reg_zero, reg_zero]
    · rw [hCpu, gCpu, fCpu, eCpu, dCpu, cCpu, bCpu, aCpu]
      simp only [advanceReg, reg_put, ite_eq_right zero, ite_eq_right temporary, ite_eq_right width, ite_eq_right tagReg]

end Snappy.FrameUncompress.RISCV64
