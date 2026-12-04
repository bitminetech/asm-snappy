import SnappyProofs.FrameUncompress.X86_64Rows

namespace Snappy.FrameUncompress.X86_64

open X86

inductive CopyWidth where
  | word | byte

def CopyWidth.size : CopyWidth → Size
  | .word => .q
  | .byte => .b

def CopyWidth.loadPC : CopyWidth → Nat
  | .word => 256
  | .byte => 281

def CopyWidth.load : CopyWidth → Instr
  | .word => ⟨.mov .q (.reg .rax) (.mem (direct .rsi)), 3⟩
  | .byte => ⟨.movx .zero .d .b .rax (.mem (direct .rsi)), 3⟩

def CopyWidth.save : CopyWidth → Instr
  | .word => ⟨.mov .q (.mem (direct .rdx)) (.reg .rax), 3⟩
  | .byte => ⟨.mov .b (.mem (direct .rdx)) (.reg .rax), 2⟩

def CopyWidth.loaded (width : CopyWidth) (s : Cpu) : Cpu :=
  move s 3 (match width with | .word => .q | .byte => .d) .rax (s.mem.readSize width.size s.regs.rsi)

def CopyWidth.copied (width : CopyWidth) (s : Cpu) : Cpu :=
  store (width.loaded s) width.save.len width.size s.regs.rdx (s.mem.readSize width.size s.regs.rsi)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem checkedCopyRows (width : CopyWidth) :
    CheckedRow width.loadPC width.load ∧ CheckedRow (width.loadPC + 3) width.save := by
  cases width <;> decide +kernel

private theorem byteReadFits (s : Cpu) : (s.mem.readSize .b s.regs.rsi).toNat < 256 := by
  change ((0#64 <<< (8 : Nat)) ||| (s.mem.read s.regs.rsi).setWidth 64).toNat < 256
  rw [BitVec.zero_shiftLeft, BitVec.zero_or]
  rw [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  exact (s.mem.read s.regs.rsi).isLt

set_option linter.unusedSimpArgs false in
private theorem loadRaw (width : CopyWidth) (s : Cpu) (live : s.ms = none) : step width.load s = width.loaded s := by
  cases width with
  | word =>
    have effect := loadDirect s live .q .rax .rsi 0 3
    change step (CopyWidth.load .word) s = move s 3 .q .rax (s.mem.readSize .q (s.regs.rsi + 0#64)) at effect
    rw [BitVec.add_zero] at effect
    exact effect
  | byte =>
    have truncated := Snappy.UncompressBlock.X86_64.trunc_small .b _ (byteReadFits s)
    simp [CopyWidth.load, CopyWidth.loaded, CopyWidth.size, move, direct, step, Cpu.stopped, live,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Value.zext, truncated]

set_option linter.unusedSimpArgs false in
private theorem storeRaw (width : CopyWidth) (s : Cpu) (live : s.ms = none) :
    step width.save (width.loaded s) = width.copied s := by
  have byte := Snappy.UncompressBlock.X86_64.trunc_small .b _ (byteReadFits s)
  have dword := Snappy.UncompressBlock.X86_64.trunc_small .d (s.mem.readSize .b s.regs.rsi)
    (by have fits := byteReadFits s; change _ < 2 ^ 32; omega)
  cases width <;>
    simp [CopyWidth.save, CopyWidth.loaded, CopyWidth.copied, CopyWidth.size, move, direct, store, step,
      Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView, byte, dword]

theorem replayCopyRows {start : Invocation} (entry : Entry start) (width : CopyWidth) {s : Cpu}
    (live : s.ms = none) (pc : s.rip = start.place.code + BitVec.ofNat 64 width.loadPC)
    (memory : CellFrame start s.mem) :
    Path start.place.code
      [instructionAccesses width.load width.load.len s, instructionAccesses width.save width.save.len (width.loaded s)]
      s (width.copied s) := by
  have rows := checkedCopyRows width
  have ready : (width.loaded s).ms = none := by cases width <;> exact live
  have final : (width.copied s).ms = none := by cases width <;> exact live
  have beforeSave : (width.loaded s).rip = start.place.code + BitVec.ofNat 64 (width.loadPC + 3) := by
    change s.rip + BitVec.ofNat 64 3 = _
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add]
  have unchanged : CellFrame start (width.loaded s).mem := by cases width <;> exact memory
  have read := singleRow (before := s) (after := width.loaded s) entry rows.1 memory pc live ready (loadRaw width s live)
  have write := singleRow (before := width.loaded s) (after := width.copied s) entry rows.2 unchanged beforeSave ready final (storeRaw width s live)
  exact read.append write

end Snappy.FrameUncompress.X86_64
