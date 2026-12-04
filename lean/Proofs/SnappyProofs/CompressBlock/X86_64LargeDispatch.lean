import SnappyProofs.CompressBlock.X86_64Threshold

namespace Snappy.CompressBlock.X86_64

open X86

def moveImmediate32 (s : Cpu) (dest : GPR) (value : Val) (length : Nat) : Cpu :=
  { s with
    regs := s.regs.set dest (Value.trunc .d value)
    rip := s.rip + BitVec.ofNat 64 length }

set_option linter.unusedSimpArgs false in
theorem moveImmediate32_eval (s : Cpu) (dest : GPR) (value : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.mov .d (.reg dest) (.imm value), length⟩ s = moveImmediate32 s dest value length := by
  simp [moveImmediate32, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc_trunc]

/-- Long inputs fall through to the linked 256-entry starting level
and its 24-bit shift. -/
theorem long_input_dispatch {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 28#64) (live : s.ms = none) (large : 17 ≤ s.regs.r9.toNat)
    (branch : canonical (base + 708#64) = true) :
    ∃ t trace, Prefix base s t 4 trace ∧ t.rip = base + 49#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = (s.regs.set .rcx 24).set .r11 256 ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  let cmp : Site := ⟨28, [0x49, 0x83, 0xf9, 0x11], ⟨.bin .cmp .q (.reg .r9) (.imm 17), 4⟩⟩
  let br : Site := ⟨32, [0x0f, 0x82, 0x9e, 0x02, 0, 0], ⟨.jcc .b 670, 6⟩⟩
  let shift : Site := ⟨38, [0xb9, 0x18, 0, 0, 0], ⟨.mov .d (.reg .rcx) (.imm 24), 5⟩⟩
  let size : Site := ⟨43, [0x41, 0xbb, 0, 1, 0, 0], ⟨.mov .d (.reg .r11) (.imm 256), 6⟩⟩
  have i0 : siteAt cmp.offset = some cmp := by decide +kernel
  have i1 : siteAt br.offset = some br := by decide +kernel
  have i2 : siteAt shift.offset = some shift := by decide +kernel
  have i3 : siteAt size.offset = some size := by decide +kernel
  have canon : canonical (base + 38#64 + 670#64) = true := by rw [BitVec.add_assoc]; exact branch
  obtain ⟨a, first, checked, aLive, aMem, aRegs, aPC, firstData⟩ := threshold_step_observed .below .r9 17 670 cmp br 4 6
    i0 i1 rfl rfl rfl (by decide) (by decide) image pc live canon
  have notShort : ¬s.regs.r9.toNat < 17 := by omega
  have aAt : a.rip = base + 38#64 := by
    rw [aPC]
    change base + 38#64 + (if decide (s.regs.r9.toNat < 17) then 670#64 else 0#64) = _
    simp [notShort]
  let b := moveImmediate32 a .rcx 24 5
  let t := moveImmediate32 b .r11 256 6
  have bPC : b.rip = base + 43#64 := by change a.rip + 5#64 = _; rw [aAt, BitVec.add_assoc]; rfl
  have tPC : t.rip = base + 49#64 := by change b.rip + 6#64 = _; rw [bPC, BitVec.add_assoc]; rfl
  have aImage : ImageLoaded base a.mem := by rwa [aMem]
  have p2 := prefix_endpoint (s := a) (m := b) (site := shift) i2 aImage aAt (by decide)
    aLive aLive (moveImmediate32_eval a .rcx 24 5 aLive) (by intro bad; cases bad)
  have p3 := prefix_endpoint (s := b) (m := t) (site := size) i3 aImage bPC (by decide)
    aLive aLive (moveImmediate32_eval b .r11 256 6 aLive) (by intro bad; cases bad)
  refine ⟨t, _, checked.append (p2.append p3), tPC, aLive, aMem, ?_, ?_⟩
  · change (a.regs.set .rcx (Value.trunc .d 24)).set .r11 (Value.trunc .d 256) = _
    rw [aRegs]
    rfl
  · exact firstData.append ((DataTrace.observation (DataTrace.empty _ _)).append
      (DataTrace.observation (DataTrace.empty _ _)))

end Snappy.CompressBlock.X86_64
