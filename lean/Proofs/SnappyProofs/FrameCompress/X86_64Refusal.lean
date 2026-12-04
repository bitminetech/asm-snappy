import SnappyProofs.FrameCompress.X86_64Prefix
import SnappyProofs.FrameCompress.X86_64Epilogue
import SnappyProofs.CompressBlock.X86_64SavedRegisters

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (ContainsByte stackPrivate saveBankState savedMemory callSaveWords
    saveWords SavedCallerRegisters word_write_frame read_saved_word saves_preserve_word)
open Snappy.ReadLength.X86_64 (Access)

private theorem save_word_keeps (m : Mem) (sp v : Val) (source dest : Nat) (apart : source + 8 ≤ dest)
    (destFits : dest ≤ 48) :
    (m.writeSize .q (sp - BitVec.ofNat 64 dest) v).readSize .q
      (sp - BitVec.ofNat 64 source) = m.readSize .q (sp - BitVec.ofNat 64 source) := by
  apply word_write_frame
  intro i inside
  rintro ⟨j, hj, collision⟩
  bv_omega

theorem bank_contains_saved (s : Cpu) : SavedCallerRegisters (saveBankState s).mem s := by
  rw [savedMemory]
  simp only [saveWords, callSaveWords, List.foldl_cons, List.foldl_nil]
  constructor
  · rw [save_word_keeps _ s.regs.rsp _ 8 48 (by decide) (by decide)]
    rw [save_word_keeps _ s.regs.rsp _ 8 40 (by decide) (by decide)]
    rw [save_word_keeps _ s.regs.rsp _ 8 32 (by decide) (by decide)]
    rw [save_word_keeps _ s.regs.rsp _ 8 24 (by decide) (by decide)]
    rw [save_word_keeps _ s.regs.rsp _ 8 16 (by decide) (by decide)]
    rw [read_saved_word]
  · rw [save_word_keeps _ s.regs.rsp _ 16 48 (by decide) (by decide)]
    rw [save_word_keeps _ s.regs.rsp _ 16 40 (by decide) (by decide)]
    rw [save_word_keeps _ s.regs.rsp _ 16 32 (by decide) (by decide)]
    rw [save_word_keeps _ s.regs.rsp _ 16 24 (by decide) (by decide)]
    rw [read_saved_word]
  · rw [save_word_keeps _ s.regs.rsp _ 24 48 (by decide) (by decide)]
    rw [save_word_keeps _ s.regs.rsp _ 24 40 (by decide) (by decide)]
    rw [save_word_keeps _ s.regs.rsp _ 24 32 (by decide) (by decide)]
    rw [read_saved_word]
  · rw [save_word_keeps _ s.regs.rsp _ 32 48 (by decide) (by decide)]
    rw [save_word_keeps _ s.regs.rsp _ 32 40 (by decide) (by decide)]
    rw [read_saved_word]
  · rw [save_word_keeps _ s.regs.rsp _ 40 48 (by decide) (by decide)]
    rw [read_saved_word]
  · rw [read_saved_word]

def refusalTrace (s : Invocation) : List (List Access) :=
  [[⟨.fetch, s.place.code + 458#64, 5⟩]] ++ restoreTrace s.place.code s.place.localBase

structure Refused (s : Invocation) (t : Cpu) : Prop where
  pc : t.rip = s.place.caller
  sp : t.regs.rsp = s.cpu.regs.rsp + 8#64
  live : t.ms = none
  status : t.regs.rax = 1#64
  rbx : t.regs.rbx = s.cpu.regs.rbx
  rbp : t.regs.rbp = s.cpu.regs.rbp
  r12 : t.regs.r12 = s.cpu.regs.r12
  r13 : t.regs.r13 = s.cpu.regs.r13
  r14 : t.regs.r14 = s.cpu.regs.r14
  r15 : t.regs.r15 = s.cpu.regs.r15
  memory : t.mem = (saveBankState s.cpu).mem

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem replay_refusal {s : Invocation} {before : Cpu} (entry : Entry s)
    (prepared : PrefixResult s before) (refused : refuses s.place) :
    ∃ finish, LocalPath s.place.code before finish (refusalTrace s) ∧ Refused s finish := by
  let status := assign before .rax (1#64 &&& Size.d.mask) 5
  have atStatus : before.rip = s.place.code + 458#64 := by
    simpa [refused, rejectedAt] using prepared.pc
  have encoded : siteAt 458 = some ⟨458, [0xb8, 1, 0, 0, 0], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩⟩ := by
    decide +kernel
  have atRestore : status.rip = s.place.code + 463#64 := by
    change before.rip + 5#64 = _
    rw [atStatus, BitVec.add_assoc]
    rfl
  have stack : status.regs.rsp = s.place.localBase := prepared.sp
  have savedStack : status.regs.rsp = s.cpu.regs.rsp - 88#64 := by
    rw [stack, Placement.localBase, entry.stack]
  have returnLink : status.mem.readSize .q (status.regs.rsp + 88#64) = s.place.caller := by
    have eq : status.regs.rsp + 88#64 = s.cpu.regs.rsp := by rw [savedStack]; bv_omega
    rw [eq]
    change before.mem.readSize .q s.cpu.regs.rsp = _
    rw [prepared.mem, saves_preserve_word, entry.stack, entry.returnWord]
    intro i hi ⟨j, hj, bad⟩
    bv_omega
  have start := LocalPath.atInstruction (before := before) (after := status)
    encoded prepared.loaded atStatus prepared.live (literal32 before .rax 1 5 prepared.live) prepared.live
  obtain ⟨finish, tail, back⟩ := replay_epilogue (s := status) prepared.loaded atRestore prepared.live
    (returnLink ▸ entry.canonicalReturn)
  have bank := bank_contains_saved s.cpu
  have stackAddress (offset : Val) : status.regs.rsp + offset = s.cpu.regs.rsp - (88#64 - offset) := by
    rw [savedStack]
    bv_omega
  refine ⟨finish, ?_, ⟨back.pc.trans returnLink, ?_, back.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    back.memory.trans prepared.mem⟩⟩
  · rw [stack] at tail
    simpa [refusalTrace, observes, Snappy.ReadLength.X86_64.instrAccesses, atStatus] using start.append tail
  · rw [back.stack, savedStack]
    bv_omega
  · rw [back.status]
    rfl
  · rw [back.rbx, stackAddress]
    exact prepared.mem ▸ bank.rbx
  · rw [back.rbp, stackAddress]
    exact prepared.mem ▸ bank.rbp
  · rw [back.r12, stackAddress]
    exact prepared.mem ▸ bank.r12
  · rw [back.r13, stackAddress]
    exact prepared.mem ▸ bank.r13
  · rw [back.r14, stackAddress]
    exact prepared.mem ▸ bank.r14
  · rw [back.r15, stackAddress]
    exact prepared.mem ▸ bank.r15

end Snappy.FrameCompress.X86_64
