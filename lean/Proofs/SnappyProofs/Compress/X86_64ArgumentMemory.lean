import SnappyProofs.Compress.X86_64BlockArgs
import SnappyProofs.Compress.X86_64EncoderLayout
import SnappyProofs.CompressBlock.X86_64StackMemory

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Site ContainsByte read_saved_word readWord_stable
  word_write_frame preserve_read_outside_writeN sourceBase sourceLength callerTarget outputBase)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem apart_word (root : Val) {left right : Nat}
    (range : left < 32 ∧ right < 32)
    (separate : left + 8 ≤ right ∨ right + 8 ≤ left) {i : Nat} (inside : i < 8) :
    ¬ContainsByte (root + BitVec.ofNat 64 right) 8 (root + BitVec.ofNat 64 left + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, address⟩
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.add_assoc, BitVec.ofNat_add_ofNat] at address
  have index := congrArg BitVec.toNat ((BitVec.add_right_inj root).mp address)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : left + i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : right + j < 2 ^ 64)] at index
  omega

private theorem source_word (base : Val) (s : Cpu) :
    (argsMemory base s).readSize .q (s.regs.rsp + 8#64) = s.regs.rbx + s.regs.r15 := by
  unfold argsMemory
  rw [word_write_frame, word_write_frame, read_saved_word]
  · intro i hi
    exact (show s.regs.rsp - 8#64 + 16#64 = s.regs.rsp + 8#64 by bv_omega) ▸
      (show s.regs.rsp - 8#64 + 24#64 = s.regs.rsp + 16#64 by bv_omega) ▸
      apart_word (left := 16) (right := 24) (s.regs.rsp - 8#64) (by decide) (by decide) hi
  · intro i hi
    have apart := apart_word (left := 16) (right := 0) (s.regs.rsp - 8#64) (by decide) (by decide) hi
    simpa [show s.regs.rsp - 8#64 + 16#64 = s.regs.rsp + 8#64 by bv_omega] using apart

private theorem count_word (base : Val) (s : Cpu) :
    (argsMemory base s).readSize .q (s.regs.rsp + 16#64) = s.regs.rax := by
  unfold argsMemory
  rw [word_write_frame, read_saved_word]
  intro i hi
  have apart := apart_word (left := 24) (right := 0) (s.regs.rsp - 8#64) (by decide) (by decide) hi
  simpa [show s.regs.rsp - 8#64 + 24#64 = s.regs.rsp + 16#64 by bv_omega] using apart

private theorem cursor_word (base : Val) (s : Cpu) :
    (argsMemory base s).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  unfold argsMemory
  rw [word_write_frame, word_write_frame, word_write_frame]
  · intro i hi
    have apart := apart_word (left := 8) (right := 16) (s.regs.rsp - 8#64) (by decide) (by decide) hi
    simpa [show s.regs.rsp - 8#64 + 8#64 = s.regs.rsp by bv_omega,
      show s.regs.rsp - 8#64 + 16#64 = s.regs.rsp + 8#64 by bv_omega] using apart
  · intro i hi
    have apart := apart_word (left := 8) (right := 24) (s.regs.rsp - 8#64) (by decide) (by decide) hi
    simpa [show s.regs.rsp - 8#64 + 8#64 = s.regs.rsp by bv_omega,
      show s.regs.rsp - 8#64 + 24#64 = s.regs.rsp + 16#64 by bv_omega] using apart
  · intro i hi
    have apart := apart_word (left := 8) (right := 0) (s.regs.rsp - 8#64) (by decide) (by decide) hi
    simpa [show s.regs.rsp - 8#64 + 8#64 = s.regs.rsp by bv_omega] using apart

theorem EncoderArgs.source {base : Val} {s ready : Cpu} (a : EncoderArgs base s ready) :
    sourceBase ready = s.regs.rbx + s.regs.r15 := by
  unfold sourceBase
  rw [a.span, a.memory, source_word]

theorem EncoderArgs.count {base : Val} {s ready : Cpu} (a : EncoderArgs base s ready) :
    sourceLength ready = s.regs.rax := by
  unfold sourceLength
  rw [a.span, BitVec.add_assoc, show 8#64 + 8#64 = 16#64 by decide, a.memory, count_word]

theorem EncoderArgs.output {base : Val} {s ready : Cpu} (a : EncoderArgs base s ready) :
    outputBase ready = s.mem.readSize .q s.regs.rsp := by
  unfold outputBase
  rw [a.cursor, a.memory, cursor_word]

theorem EncoderArgs.link {base : Val} {s ready : Cpu} (a : EncoderArgs base s ready) :
    callerTarget ready = base + 207#64 := by
  unfold callerTarget
  rw [a.sp, a.memory]
  unfold argsMemory
  rw [read_saved_word]

theorem EncoderArgs.unaffected {base : Val} {s ready : Cpu} (a : EncoderArgs base s ready) {addr : Val}
    (awayLink : ¬ContainsByte (s.regs.rsp - 8#64) 8 addr)
    (awaySource : ¬ContainsByte (s.regs.rsp + 8#64) 8 addr)
    (awayCount : ¬ContainsByte (s.regs.rsp + 16#64) 8 addr) :
    ready.mem.read addr = s.mem.read addr := by
  rw [a.memory]
  unfold argsMemory
  change (((s.mem.writeN _ _ 8).writeN _ _ 8).writeN _ _ 8).read addr = _
  rw [preserve_read_outside_writeN _ _ _ _ _ awayLink, preserve_read_outside_writeN _ _ _ _ _ awayCount,
    preserve_read_outside_writeN _ _ _ _ _ awaySource]

end Snappy.Compress.X86_64
