import SnappyProofs.FrameCompress.X86_64FinalBytes
import SnappyProofs.FrameCompress.X86_64Runtime

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.CompressBlock.X86_64 (ContainsByte world spanBytes)

structure Returned (s : Invocation) (before after : Cpu) : Prop where
  pc : after.rip = s.place.caller
  stack : after.regs.rsp = s.cpu.regs.rsp + 8#64
  live : after.ms = none
  status : after.regs.rax = before.regs.rax
  memory : after.mem = before.mem
  rbx : after.regs.rbx = s.cpu.regs.rbx
  rbp : after.regs.rbp = s.cpu.regs.rbp
  r12 : after.regs.r12 = s.cpu.regs.r12
  r13 : after.regs.r13 = s.cpu.regs.r13
  r14 : after.regs.r14 = s.cpu.regs.r14
  r15 : after.regs.r15 = s.cpu.regs.r15

theorem replay_finish {s : Invocation} {cpu : Cpu} (entry : Entry s)
    (stack : cpu.regs.rsp = s.place.localBase) (site : cpu.rip = s.place.code + 463#64)
    (live : cpu.ms = none) (image : ImageLoaded s.place.code cpu.mem) (saved : SavedAt s cpu) :
    ∃ finish, LocalPath s.place.code cpu finish (restoreTrace s.place.code s.place.localBase) ∧ Returned s cpu finish := by
  have link : cpu.regs.rsp + 88#64 = s.place.entryStack := by
    rw [stack, Placement.localBase]
    bv_omega
  obtain ⟨finish, path, outcome⟩ := replay_epilogue image site live (by
    rw [link, saved.return_word entry]
    exact entry.canonicalReturn)
  have bankInfo := bank_contains_saved s.cpu
  have locate (i : Nat) : cpu.regs.rsp + BitVec.ofNat 64 (40 + i) =
      s.cpu.regs.rsp - 48#64 + BitVec.ofNat 64 i := by
    rw [stack, Placement.localBase, entry.stack, BitVec.ofNat_add, ← BitVec.add_assoc]
    bv_omega
  rw [stack] at path
  refine ⟨finish, path, ⟨?_, ?_, outcome.live, outcome.status, outcome.memory, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [outcome.pc, link, saved.return_word entry]
  · rw [outcome.stack, stack, Placement.localBase, entry.stack]
    bv_omega
  · have a := locate 40
    change cpu.regs.rsp + 80#64 = _ at a
    rw [outcome.rbx, a, saved.bank_word entry (off := 40) (by decide)]
    simpa [show s.cpu.regs.rsp - 48#64 + BitVec.ofNat 64 40 = s.cpu.regs.rsp - 8#64 by bv_omega] using bankInfo.rbx
  · have a := locate 32
    change cpu.regs.rsp + 72#64 = _ at a
    rw [outcome.rbp, a, saved.bank_word entry (off := 32) (by decide)]
    simpa [show s.cpu.regs.rsp - 48#64 + BitVec.ofNat 64 32 = s.cpu.regs.rsp - 16#64 by bv_omega] using bankInfo.rbp
  · have a := locate 24
    change cpu.regs.rsp + 64#64 = _ at a
    rw [outcome.r12, a, saved.bank_word entry (off := 24) (by decide)]
    simpa [show s.cpu.regs.rsp - 48#64 + BitVec.ofNat 64 24 = s.cpu.regs.rsp - 24#64 by bv_omega] using bankInfo.r12
  · have a := locate 16
    change cpu.regs.rsp + 56#64 = _ at a
    rw [outcome.r13, a, saved.bank_word entry (off := 16) (by decide)]
    simpa [show s.cpu.regs.rsp - 48#64 + BitVec.ofNat 64 16 = s.cpu.regs.rsp - 32#64 by bv_omega] using bankInfo.r13
  · have a := locate 8
    change cpu.regs.rsp + 48#64 = _ at a
    rw [outcome.r14, a, saved.bank_word entry (off := 8) (by decide)]
    simpa [show s.cpu.regs.rsp - 48#64 + BitVec.ofNat 64 8 = s.cpu.regs.rsp - 40#64 by bv_omega] using bankInfo.r14
  · have a := locate 0
    change cpu.regs.rsp + 40#64 = _ at a
    rw [outcome.r15, a, saved.bank_word entry (off := 0) (by decide)]
    simpa using bankInfo.r15

end Snappy.FrameCompress.X86_64
