import SnappyProofs.FrameUncompress.X86_64Reserved

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

set_option maxRecDepth 25000 in
private theorem dispatchRows :
    CheckedRow 157 (compareDword .rcx 255 6) ∧ CheckedRow 163 ⟨.jcc .e 269, 6⟩ ∧
    CheckedRow 169 (compareDword .rcx 1 3) ∧ CheckedRow 172 ⟨.jcc .a 282, 6⟩ := by decide +kernel

def dispatchEvents (p : Placement) (tag : UInt8) : List (List Access) :=
  [fetchEvent p.code 157 6, fetchEvent p.code 163 6] ++
    if tag.toNat = 255 then [] else [fetchEvent p.code 169 3, fetchEvent p.code 172 6]

def dispatchTarget (p : Placement) (tag : UInt8) : Val :=
  p.code + (if tag.toNat = 255 then 438#64 else if 1 < tag.toNat then 460#64 else 178#64)

set_option maxRecDepth 25000 in
theorem dispatchReplay {start : Invocation} (entry : Entry start) {s : Cpu} {tag : UInt8}
    (pc : s.rip = start.place.code + 157#64) (live : s.ms = none) (memory : CellFrame start s.mem)
    (value : s.regs.rcx.toNat = tag.toNat) :
    ∃ final, Path start.place.code (dispatchEvents start.place tag) s final ∧ final.rip = dispatchTarget start.place tag ∧
      final.ms = none ∧ final.mem = s.mem ∧ final.regs = s.regs := by
  obtain ⟨r0, r1, r2, r3⟩ := dispatchRows
  let a := comparedDword s .rcx 255 6
  let b := a.setRip (start.place.code + BitVec.ofNat 64 (if Cc.e.eval a.flags then 438 else 163 + 6))
  have aPC : a.rip = start.place.code + 163#64 := by
    change s.rip + 6#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  have p0 := fetchOnlyRow (before := s) (after := a) entry r0 memory pc live live (compareDwordStep s .rcx 255 6 live) rfl
  have p1 := conditionalRow entry r1 aPC live memory
    (show BitVec.ofNat 64 (163 + 6) + 269 = 438#64 by decide +kernel) (by decide : 438 < 567)
  change Path start.place.code [fetchEvent start.place.code 157 6] s a at p0
  change Path start.place.code [fetchEvent start.place.code 163 6] a b at p1
  have small : (s.regs.get .rcx).toNat < 2 ^ 32 := by
    change s.regs.rcx.toNat < _
    rw [value]
    have fits : tag.toNat < 256 := tag.toBitVec.isLt
    omega
  have identifier : Cc.e.eval a.flags = decide (tag.toNat = 255) := by
    change a.flags.zf = _
    rw [comparedDwordZero _ _ _ _ small (by decide)]
    change decide (s.regs.rcx = 255#64) = _
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      have equal : s.regs.rcx = 255#64 := of_decide_eq_true h
      exact decide_eq_true (value.symm.trans (congrArg BitVec.toNat equal))
    · intro h
      have equal : tag.toNat = 255 := of_decide_eq_true h
      exact decide_eq_true (BitVec.eq_of_toNat_eq (value.trans equal))
  by_cases stream : tag.toNat = 255
  · refine ⟨b, ?_, ?_, live, rfl, rfl⟩
    · simpa only [dispatchEvents, stream, ite_true, List.cons_append, List.nil_append] using p0.append p1
    · change start.place.code + BitVec.ofNat 64 (if Cc.e.eval a.flags then 438 else 163 + 6) = _
      rw [identifier]
      simp [stream, dispatchTarget]
  · have bPC : b.rip = start.place.code + 169#64 := by
      change start.place.code + BitVec.ofNat 64 (if Cc.e.eval a.flags then 438 else 163 + 6) = _
      rw [identifier]
      simp [stream]
    let c := comparedDword b .rcx 1 3
    let final := c.setRip (start.place.code + BitVec.ofNat 64 (if Cc.a.eval c.flags then 460 else 172 + 6))
    have cPC : c.rip = start.place.code + 172#64 := by
      change b.rip + 3#64 = _
      rw [bPC, BitVec.add_assoc] <;> rfl
    have p2 := fetchOnlyRow (before := b) (after := c) entry r2 memory bPC live live (compareDwordStep b .rcx 1 3 live) rfl
    have p3 := conditionalRow entry r3 cPC live memory
      (show BitVec.ofNat 64 (172 + 6) + 282 = 460#64 by decide +kernel) (by decide : 460 < 567)
    change Path start.place.code [fetchEvent start.place.code 169 3] b c at p2
    change Path start.place.code [fetchEvent start.place.code 172 6] c final at p3
    have skipped : Cc.a.eval c.flags = decide (1 < tag.toNat) := by
      have complement (flags : Flags) : Cc.a.eval flags = Bool.not (Cc.be.eval flags) := by
        simp [Cc.eval, Bool.not_or]
      rw [complement]
      change Bool.not (Cc.be.eval (comparedDword b .rcx 1 3).flags) = _
      rw [comparedDwordBelow b .rcx 1 3 small (by decide)]
      change (!decide (s.regs.rcx.toNat ≤ 1)) = _
      rw [value]
      exact Bool.eq_iff_iff.mpr (by simp)
    refine ⟨final, ?_, ?_, live, rfl, rfl⟩
    · simpa only [dispatchEvents, stream, ite_false, List.cons_append, List.nil_append] using
        p0.append (p1.append (p2.append p3))
    · change start.place.code + BitVec.ofNat 64 (if Cc.a.eval c.flags then 460 else 172 + 6) = _
      rw [skipped]
      by_cases skip : 1 < tag.toNat <;> simp [stream, skip, dispatchTarget]

end Snappy.FrameUncompress.X86_64
