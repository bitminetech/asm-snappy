import SnappyProofs.FrameUncompress.X86_64HeaderGate

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.UncompressBlock.X86_64 (compare_zero)

theorem aboveOfSub (left right : Val) (flags : Flags) :
    Cc.a.eval (Flags.sub .q left right flags) = decide (right.toNat < left.toNat) := by
  have eq : left = right ↔ left.toNat = right.toNat := ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  simp only [Cc.eval, carryOfSub, compare_zero, eq]
  exact Bool.eq_iff_iff.mpr (by simp; omega)

set_option maxRecDepth 25000 in
private theorem boundsRows :
    CheckedRow 133 ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩ ∧
    CheckedRow 136 ⟨.bin .sub .q (.reg .rdx) (.reg .r15), 3⟩ ∧
    CheckedRow 139 ⟨.bin .sub .q (.reg .rdx) (.imm 4), 4⟩ ∧
    CheckedRow 143 ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩ ∧
    CheckedRow 146 ⟨.jcc .a 388, 6⟩ ∧
    CheckedRow 152 ⟨.lea .q .rsi (indexed .rbx .r15 4), 5⟩ := by decide +kernel

def boundsEvents (p : Placement) (used width : Nat) : List (List Access) :=
  [fetchEvent p.code 133 3, fetchEvent p.code 136 3, fetchEvent p.code 139 4,
    fetchEvent p.code 143 3, fetchEvent p.code 146 6] ++
    if p.bytes.size < used + 4 + width then [] else [fetchEvent p.code 152 5]

structure ChunkBounds (start : Invocation) (s : Cpu) (used width : Nat) : Prop where
  pc : s.rip = start.place.code + 133#64
  live : s.ms = none
  memory : CellFrame start s.mem
  widthValue : s.regs.rax.toNat = width
  sizeValue : s.regs.r12.toNat = start.place.bytes.size
  data : s.regs.rbx = start.place.data
  doneValue : s.regs.r15.toNat = used
  doneWord : s.regs.r15 = BitVec.ofNat 64 used
  headerFits : used + 4 ≤ start.place.bytes.size

structure ChunkBoundResult (start : Invocation) (before after : Cpu) (used width : Nat) : Prop where
  pc : after.rip = start.place.code + (if start.place.bytes.size < used + 4 + width then 540#64 else 157#64)
  live : after.ms = none
  memory : after.mem = before.mem
  payload : used + 4 + width ≤ start.place.bytes.size → after.regs.rsi = start.place.data + BitVec.ofNat 64 (used + 4)
  keep : ∀ r : GPR, r ≠ .rdx → r ≠ .rsi → after.regs.get r = before.regs.get r

set_option maxRecDepth 25000 in
set_option maxHeartbeats 9000000 in
theorem chunkBoundsReplay {start : Invocation} (entry : Entry start) {s : Cpu} {used width : Nat}
    (ready : ChunkBounds start s used width) :
    ∃ final, Path start.place.code (boundsEvents start.place used width) s final ∧
      ChunkBoundResult start s final used width := by
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := boundsRows
  let a := move s 3 .q .rdx s.regs.r12
  let b := subtractRegs a .rdx .r15 3
  let c := move (b.setFlags (Flags.sub .q b.regs.rdx 4#64 b.flags)) 4 .q .rdx (b.regs.rdx - 4#64)
  let d := compareWords c 3 c.regs.rax c.regs.rdx
  let e := d.setRip (start.place.code + BitVec.ofNat 64 (if Cc.a.eval d.flags then 540 else 146 + 6))
  have aPC : a.rip = start.place.code + 136#64 := by
    change s.rip + 3#64 = _
    rw [ready.pc, BitVec.add_assoc] <;> rfl
  have bPC : b.rip = start.place.code + 139#64 := by
    change a.rip + 3#64 = _
    rw [aPC, BitVec.add_assoc] <;> rfl
  have cPC : c.rip = start.place.code + 143#64 := by
    change b.rip + 4#64 = _
    rw [bPC, BitVec.add_assoc] <;> rfl
  have dPC : d.rip = start.place.code + 146#64 := by
    change c.rip + 3#64 = _
    rw [cPC, BitVec.add_assoc] <;> rfl
  have p0 := fetchOnlyRow (before := s) (after := a) entry r0 ready.memory ready.pc ready.live ready.live
    (moveWord s ready.live .rdx .r12 3) rfl
  have p1 := fetchOnlyRow (before := a) (after := b) entry r1 ready.memory aPC ready.live ready.live
    (subtractRegsStep a ready.live .rdx .r15 3) rfl
  have p2 := fetchOnlyRow (before := b) (after := c) entry r2 ready.memory bPC ready.live ready.live
    (subtractConstant b ready.live .rdx 4 4) rfl
  have p3 := fetchOnlyRow (before := c) (after := d) entry r3 ready.memory cPC ready.live ready.live
    (compareWordRegs c ready.live .rax .rdx 3) rfl
  have p4 := conditionalRow entry r4 dPC ready.live ready.memory
    (show BitVec.ofNat 64 (146 + 6) + 388 = BitVec.ofNat 64 540 by decide +kernel) (by decide : 540 < 567)
  change Path start.place.code _ d e at p4
  have bSlack : b.regs.rdx.toNat = start.place.bytes.size - used := by
    change (s.regs.r12 - s.regs.r15).toNat = _
    have needed : s.regs.r15.toNat ≤ s.regs.r12.toNat := by
      rw [ready.doneValue, ready.sizeValue]
      have := ready.headerFits
      omega
    rw [BitVec.toNat_sub_of_le needed, ready.doneValue, ready.sizeValue]
  have cSlack : c.regs.rdx.toNat = start.place.bytes.size - (used + 4) := by
    change (b.regs.rdx - 4#64).toNat = _
    have enough : (4#64).toNat ≤ b.regs.rdx.toNat := by
      rw [bSlack]
      change 4 ≤ _
      have := ready.headerFits
      omega
    rw [BitVec.toNat_sub_of_le enough, bSlack]
    change start.place.bytes.size - used - 4 = _
    omega
  have short : Cc.a.eval d.flags = decide (start.place.bytes.size < used + 4 + width) := by
    change Cc.a.eval (Flags.sub .q c.regs.rax c.regs.rdx c.flags) = _
    rw [aboveOfSub, cSlack]
    change decide (start.place.bytes.size - (used + 4) < s.regs.rax.toNat) = _
    rw [ready.widthValue]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; have := ready.headerFits; omega)
  have path := p0.append (p1.append (p2.append (p3.append p4)))
  by_cases past : start.place.bytes.size < used + 4 + width
  · refine ⟨e, ?_, ⟨?_, ready.live, rfl, fun good => False.elim (by omega), ?_⟩⟩
    · simpa only [boundsEvents, past, ite_true, List.cons_append, List.nil_append] using path
    · change start.place.code + BitVec.ofNat 64 (if Cc.a.eval d.flags then 540 else 146 + 6) = _
      rw [short]
      simp [past]
    · intro r skipD _
      cases r <;> first | contradiction | rfl
  · have ePC : e.rip = start.place.code + 152#64 := by
      change start.place.code + BitVec.ofNat 64 (if Cc.a.eval d.flags then 540 else 146 + 6) = _
      rw [short]
      simp [past]
    let f := move e 5 .q .rsi (s.regs.rbx + s.regs.r15 + 4#64)
    have p5 := fetchOnlyRow (before := e) (after := f) entry r5 ready.memory ePC ready.live ready.live
      (addressIndexed e ready.live .rsi .rbx .r15 4 5) rfl
    refine ⟨f, ?_, ⟨?_, ready.live, rfl, ?_, ?_⟩⟩
    · simpa only [boundsEvents, past, ite_false, List.cons_append, List.nil_append] using path.append p5
    · change e.rip + 5#64 = _
      rw [ePC, BitVec.add_assoc, ite_eq_right past] <;> rfl
    · intro _
      change s.regs.rbx + s.regs.r15 + 4#64 = _
      rw [ready.data, ready.doneWord, BitVec.add_assoc, BitVec.ofNat_add]
    · intro r skipD skipS
      cases r <;> first | contradiction | rfl

end Snappy.FrameUncompress.X86_64
