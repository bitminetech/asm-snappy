import SnappyProofs.Compress.X86_64Front
import SnappyProofs.Compress.X86_64Expected
import SnappyProofs.Compress.X86_64Epilogue
import SnappyProofs.CompressBlock.X86_64SavedRegisters

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Extent ContainsByte saveBankState callSaveWords saveWords
  SavedCallerRegisters word_write_frame read_saved_word readWord_stable)

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem stack_words_apart (sp : Val) {first second : Nat}
    (bounded : first ≤ 48 ∧ second ≤ 48) (apart : first + 8 ≤ second ∨ second + 8 ≤ first) :
    ∀ i < 8, ¬ContainsByte (sp - BitVec.ofNat 64 second) 8 (sp - BitVec.ofNat 64 first + BitVec.ofNat 64 i) := by
  intro i hi
  rintro ⟨j, fits, eq⟩
  have contradiction : sp - BitVec.ofNat 64 first + BitVec.ofNat 64 i =
      sp - BitVec.ofNat 64 second + BitVec.ofNat 64 j := eq
  bv_omega

theorem saved_bank_registers (s : Invocation) :
    SavedCallerRegisters (savedMemory s) s.cpu := by
  unfold savedMemory
  rw [Snappy.CompressBlock.X86_64.savedMemory]
  constructor <;> simp only [saveWords, callSaveWords, List.foldl_cons, List.foldl_nil]
  · rw [word_write_frame (stack_words_apart (first := 8) (second := 48)
      _ (by decide) (by decide)),
    word_write_frame (stack_words_apart (first := 8) (second := 40)
      _ (by decide) (by decide)),
    word_write_frame (stack_words_apart (first := 8) (second := 32)
      _ (by decide) (by decide)),
    word_write_frame (stack_words_apart (first := 8) (second := 24)
      _ (by decide) (by decide)),
    word_write_frame (stack_words_apart (first := 8) (second := 16)
      _ (by decide) (by decide)),
    read_saved_word]
  · rw [word_write_frame (stack_words_apart (first := 16) (second := 48)
      _ (by decide) (by decide)),
    word_write_frame (stack_words_apart (first := 16) (second := 40)
      _ (by decide) (by decide)),
    word_write_frame (stack_words_apart (first := 16) (second := 32)
      _ (by decide) (by decide)),
    word_write_frame (stack_words_apart (first := 16) (second := 24)
      _ (by decide) (by decide)),
    read_saved_word]
  · rw [word_write_frame (stack_words_apart (first := 24) (second := 48)
      _ (by decide) (by decide)),
    word_write_frame (stack_words_apart (first := 24) (second := 40)
      _ (by decide) (by decide)),
    word_write_frame (stack_words_apart (first := 24) (second := 32)
      _ (by decide) (by decide)),
    read_saved_word]
  · rw [word_write_frame (stack_words_apart (first := 32) (second := 48)
      _ (by decide) (by decide)),
    word_write_frame (stack_words_apart (first := 32) (second := 40)
      _ (by decide) (by decide)),
    read_saved_word]
  · rw [word_write_frame (stack_words_apart (first := 40) (second := 48)
      _ (by decide) (by decide)),
    read_saved_word]
  · rw [read_saved_word]

def SavedAt (s : Invocation) (cpu : Cpu) : Prop :=
  MemoryAgrees s.place.savedStack (savedMemory s) cpu.mem ∧
    MemoryAgrees s.place.returnSlot (savedMemory s) cpu.mem

theorem SavedAt.word {s : Invocation} {cpu : Cpu} (kept : SavedAt s cpu)
    {j : Nat} (fit : j + 8 ≤ 48) :
    cpu.mem.readSize .q (s.place.entryStack - 48#64 + BitVec.ofNat 64 j) =
      (savedMemory s).readSize .q (s.place.entryStack - 48#64 + BitVec.ofNat 64 j) := by
  apply readWord_stable
  intro i wide
  apply kept.1
  refine ⟨j + i, by change j + i < 48; omega, ?_⟩
  change s.place.entryStack - 48#64 + BitVec.ofNat 64 j + BitVec.ofNat 64 i =
    s.place.entryStack - 152#64 + 104#64 + BitVec.ofNat 64 (j + i)
  rw [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]
  bv_omega

theorem SavedAt.link {s : Invocation} {cpu : Cpu} (entry : Entry s) (kept : SavedAt s cpu) :
    cpu.mem.readSize .q s.place.entryStack = s.place.caller := by
  have cell := readWord_stable (m := savedMemory s) (n := cpu.mem) (address := s.place.entryStack)
    (fun i wide => kept.2 _ ⟨i, wide, rfl⟩)
  exact cell.trans (savedLink entry)

theorem epilogue_abi {s : Invocation} {before after : Cpu} (entry : Entry s) (kept : SavedAt s before)
    (sp : before.regs.rsp = s.place.localBase) (restored : Restored before after) :
    ABI s {s with cpu := after} := by
  have bank := saved_bank_registers s
  have saved (j : Nat) (fit : j + 8 ≤ 48) :
      before.mem.readSize .q (before.regs.rsp + BitVec.ofNat 64 (40 + j)) =
      (savedMemory s).readSize .q (s.place.entryStack - 48#64 + BitVec.ofNat 64 j) := by
    rw [sp, Placement.localBase, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]
    have offset : s.place.entryStack - 88#64 + 40#64 = s.place.entryStack - 48#64 := by bv_omega
    rw [offset]
    exact kept.word fit
  refine ⟨?_, restored.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change after.rip = s.place.caller
    rw [restored.pc, sp, Placement.localBase, BitVec.sub_add_cancel]
    exact kept.link entry
  · change after.regs.rsp = s.cpu.regs.rsp + 8#64
    rw [restored.stack, sp, entry.stack, Placement.localBase]
    bv_omega
  · have atWord := saved 40 (by decide)
    change after.regs.rbx = s.cpu.regs.rbx
    rw [restored.rbx, atWord]
    have address : s.place.entryStack - 48#64 + BitVec.ofNat 64 40 = s.cpu.regs.rsp - 8#64 := by
      rw [entry.stack]
      bv_omega
    rw [address]
    exact bank.rbx
  · have atWord := saved 32 (by decide)
    change after.regs.rbp = s.cpu.regs.rbp
    rw [restored.rbp, atWord]
    have address : s.place.entryStack - 48#64 + BitVec.ofNat 64 32 = s.cpu.regs.rsp - 16#64 := by
      rw [entry.stack]
      bv_omega
    rw [address]
    exact bank.rbp
  · have atWord := saved 24 (by decide)
    change after.regs.r12 = s.cpu.regs.r12
    rw [restored.r12, atWord]
    have address : s.place.entryStack - 48#64 + BitVec.ofNat 64 24 = s.cpu.regs.rsp - 24#64 := by
      rw [entry.stack]
      bv_omega
    rw [address]
    exact bank.r12
  · have atWord := saved 16 (by decide)
    change after.regs.r13 = s.cpu.regs.r13
    rw [restored.r13, atWord]
    have address : s.place.entryStack - 48#64 + BitVec.ofNat 64 16 = s.cpu.regs.rsp - 32#64 := by
      rw [entry.stack]
      bv_omega
    rw [address]
    exact bank.r13
  · have atWord := saved 8 (by decide)
    change after.regs.r14 = s.cpu.regs.r14
    rw [restored.r14, atWord]
    have address : s.place.entryStack - 48#64 + BitVec.ofNat 64 8 = s.cpu.regs.rsp - 40#64 := by
      rw [entry.stack]
      bv_omega
    rw [address]
    exact bank.r14
  · have atWord := saved 0 (by decide)
    change after.regs.r15 = s.cpu.regs.r15
    rw [restored.r15, atWord]
    have address : s.place.entryStack - 48#64 + BitVec.ofNat 64 0 = s.cpu.regs.rsp - 48#64 := by
      rw [entry.stack]
      bv_omega
    rw [address]
    exact bank.r15

theorem finish_return {s : Invocation} {before : Cpu} (entry : Entry s) (kept : SavedAt s before)
    (sp : before.regs.rsp = s.place.localBase) (image : ImageLoaded s.place.code before.mem)
    (pc : before.rip = s.place.code + 248#64) (live : before.ms = none) :
    ∃ after, Path s.place.code before after 8 (restoreTrace s.place.code s.place.localBase s.place.caller) ∧
      ABI s {s with cpu := after} ∧ after.mem = before.mem ∧ after.regs.rax = before.regs.rax := by
  have target : before.mem.readSize .q (before.regs.rsp + 88#64) = s.place.caller := by
    rw [sp, Placement.localBase, BitVec.sub_add_cancel]
    exact kept.link entry
  obtain ⟨after, tail, result⟩ := replay_epilogue image pc live (target.symm ▸ entry.canonicalReturn)
  rw [target, sp] at tail
  exact ⟨after, tail, epilogue_abi entry kept sp result, result.memory, result.status⟩

end Snappy.Compress.X86_64
