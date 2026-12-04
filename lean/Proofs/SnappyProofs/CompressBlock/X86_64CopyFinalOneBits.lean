import SnappyProofs.CompressBlock.X86_64TagArithmetic

namespace Snappy.CompressBlock.X86_64

open X86

def copyOneDistanceBits (distance : Val) : Val := (distance >>> (8 : Nat)) <<< (5 : Nat)
def copyOneLengthBits (length : Val) : Val := (length - 4) <<< (2 : Nat)
def copyOneTagVal (distance length : Val) : Val := (copyOneDistanceBits distance ||| copyOneLengthBits length) ||| 1

theorem prepare_copy_one_distance {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 418#64) (live : s.ms = none) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.rip = base + 429#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = s.regs.set .rdx (copyOneDistanceBits s.regs.r11) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let move : Site := ⟨418, [0x4c, 0x89, 0xda], ⟨.mov .q (.reg .rdx) (.reg .r11), 3⟩⟩
  let right : Site := ⟨421, [0x48, 0xc1, 0xea, 8], wordShift .shr .rdx 8⟩
  let left : Site := ⟨425, [0x48, 0xc1, 0xe2, 5], wordShift .shl .rdx 5⟩
  let a := moveRegister s .rdx .r11 3
  let b := step right.instruction a
  let t := step left.instruction b
  have i0 : siteAt move.offset = some move := by decide +kernel
  have i1 : siteAt right.offset = some right := by decide +kernel
  have i2 : siteAt left.offset = some left := by decide +kernel
  have aPC : a.rip = base + 421#64 := by change s.rip + 3#64 = _; rw [pc, BitVec.add_assoc]; rfl
  obtain ⟨bRegs, bMem, bLive, bRip⟩ := shiftRight_tag a .rdx 8 (by decide) live
  have bPC : b.rip = base + 425#64 := by rw [bRip, aPC, BitVec.add_assoc]; rfl
  have bImage : ImageLoaded base b.mem := by rw [bMem]; exact image
  obtain ⟨tRegs, tMem, tLive, tRip⟩ := shiftLeft_tag b .rdx 5 (by decide) bLive
  have tPC : t.rip = base + 429#64 := by rw [tRip, bPC, BitVec.add_assoc]; rfl
  have p0 := prefix_endpoint (s := s) (m := a) (site := move) i0 image pc (by decide)
    live live (moveRegister_eval s .rdx .r11 3 live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := right) i1 image aPC (by decide)
    live bLive rfl (by intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := t) (site := left) i2 bImage bPC (by decide)
    bLive tLive rfl (by intro bad; cases bad)
  refine ⟨t, _, p0.append (p1.append p2), tPC, tLive, tMem.trans bMem, ?_, (DataTrace.observation (DataTrace.empty _ _)).append ((DataTrace.observation (DataTrace.empty _ _)).append (DataTrace.observation (DataTrace.empty _ _)))⟩
  rw [tRegs, bRegs]
  rfl

theorem pack_copy_one_tag {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 429#64) (live : s.ms = none) :
    ∃ t trace, Prefix base s t 4 trace ∧ t.rip = base + 444#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = (s.regs.set .rax (copyOneLengthBits s.regs.rax)).set .rdx
        ((s.regs.rdx ||| copyOneLengthBits s.regs.rax) ||| 1) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let sub : Site := ⟨429, [0x48, 0x83, 0xe8, 4], ⟨.bin .sub .q (.reg .rax) (.imm 4), 4⟩⟩
  let left : Site := ⟨433, [0x48, 0xc1, 0xe0, 2], wordShift .shl .rax 2⟩
  let combine : Site := ⟨437, [0x48, 0x09, 0xc2], ⟨.bin .or .q (.reg .rdx) (.reg .rax), 3⟩⟩
  let tag : Site := ⟨440, [0x48, 0x83, 0xca, 1], ⟨.bin .or .q (.reg .rdx) (.imm 1), 4⟩⟩
  let a := subtractRegister s .rax 4 4
  let b := step left.instruction a
  let c := step combine.instruction b
  let t := step tag.instruction c
  have i0 : siteAt sub.offset = some sub := by decide +kernel
  have i1 : siteAt left.offset = some left := by decide +kernel
  have i2 : siteAt combine.offset = some combine := by decide +kernel
  have i3 : siteAt tag.offset = some tag := by decide +kernel
  have aPC : a.rip = base + 433#64 := by change s.rip + 4#64 = _; rw [pc, BitVec.add_assoc]; rfl
  obtain ⟨bRegs, bMem, bLive, bRip⟩ := shiftLeft_tag a .rax 2 (by decide) live
  have bPC : b.rip = base + 437#64 := by rw [bRip, aPC, BitVec.add_assoc]; rfl
  have bImage : ImageLoaded base b.mem := by rw [bMem]; exact image
  obtain ⟨cRegs, cMem, cLive, cRip⟩ := orReg_tag b .rdx .rax 3 bLive
  have cPC : c.rip = base + 440#64 := by rw [cRip, bPC, BitVec.add_assoc]; rfl
  have cImage : ImageLoaded base c.mem := by rw [cMem]; exact bImage
  obtain ⟨tRegs, tMem, tLive, tRip⟩ := orImm_tag c .rdx 1 4 cLive
  have tPC : t.rip = base + 444#64 := by rw [tRip, cPC, BitVec.add_assoc]; rfl
  have p0 := prefix_endpoint (s := s) (m := a) (site := sub) i0 image pc (by decide)
    live live (subtractImm_eval s .rax 4 4 live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := left) i1 image aPC (by decide)
    live bLive rfl (by intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := c) (site := combine) i2 bImage bPC (by decide)
    bLive cLive rfl (by intro bad; cases bad)
  have p3 := prefix_endpoint (s := c) (m := t) (site := tag) i3 cImage cPC (by decide)
    cLive tLive rfl (by intro bad; cases bad)
  refine ⟨t, _, p0.append (p1.append (p2.append p3)), tPC, tLive, tMem.trans (cMem.trans bMem), ?_, (DataTrace.observation (DataTrace.empty _ _)).append ((DataTrace.observation (DataTrace.empty _ _)).append ((DataTrace.observation (DataTrace.empty _ _)).append (DataTrace.observation (DataTrace.empty _ _))))⟩
  rw [tRegs, cRegs, bRegs]
  rfl

end Snappy.CompressBlock.X86_64
