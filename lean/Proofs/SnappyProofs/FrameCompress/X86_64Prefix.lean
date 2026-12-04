import SnappyProofs.FrameCompress.X86_64OutputGate
import SnappyProofs.FrameCompress.X86_64Prologue
import SnappyProofs.CompressBlock.X86_64StackFrame

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.CompressBlock.X86_64 (Extent saveBankState stackPrivate stack_slot saves_preserve_word)
open Snappy.ReadLength.X86_64 (Access)

def refuses (p : Placement) : Prop :=
  p.scratchCapacity < scratchBytes ∨ p.outputCapacity < 24 + SnappyReference.frameBound p.input.size

instance (p : Placement) : Decidable (refuses p) := by unfold refuses; infer_instance

private theorem Entry.saved_area {s : Invocation} (entry : Entry s) {address : Val}
    (saved : stackPrivate s.cpu address) : s.place.stack.contains address := by
  obtain ⟨i, inside, point⟩ := saved
  change i < 56 at inside
  change address = s.cpu.regs.rsp - 56#64 + BitVec.ofNat 64 i at point
  refine ⟨96 + i, by change 96 + i < 152; omega, ?_⟩
  change address = s.place.entryStack - 152#64 + BitVec.ofNat 64 (96 + i)
  rw [point, entry.stack, BitVec.ofNat_add, ← BitVec.add_assoc]
  have offset (sp : Val) : sp - 152#64 + 96#64 = sp - 56#64 := by bv_omega
  exact congrArg (fun a : Val => a + BitVec.ofNat 64 i) (offset s.place.entryStack).symm

private theorem Entry.save_word {s : Invocation} (entry : Entry s) {area : Extent}
    (borrowed : area ∈ s.place.borrowed ++ [s.place.workspace, s.place.output])
    {i : Nat} (inside : i + 8 ≤ area.width) :
    (saveBankState s.cpu).mem.readSize .q (area.base + BitVec.ofNat 64 i) =
      s.cpu.mem.readSize .q (area.base + BitVec.ofNat 64 i) := by
  apply saves_preserve_word
  intro j hj saved
  have known : area.contains (area.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
    refine ⟨i + j, by omega, ?_⟩
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact entry.separatedStack area borrowed _ (entry.saved_area saved) known

private theorem Entry.separate_prefix {s : Invocation} (entry : Entry s) :
    StackSeparate s.place.code s.cpu.regs.rsp := by
  intro off ho depth hd i hi collision
  have saved : stackPrivate s.cpu
      (s.cpu.regs.rsp - BitVec.ofNat 64 (8 * (depth + 1)) + BitVec.ofNat 64 i) :=
    stack_slot (by omega : depth < 7) hi
  have slot := entry.saved_area saved
  have code : s.place.wrapper.contains (s.place.code + BitVec.ofNat 64 off) := ⟨off, ho, rfl⟩
  exact entry.separatedStack s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions]) _ slot
    (collision ▸ code)

def prefixTrace (s : Invocation) : List (List Access) :=
  bankTrace s.place.code s.place.entryStack ++ headerTrace s.place.code s.place.header ++
    scratchTrace s.place.code s.place.scratch ++
    (if s.place.scratchCapacity < scratchBytes then []
      else outputGateTrace s.place.code s.place.target (decide (s.place.outputCapacity < 24)))

structure PrefixResult (s : Invocation) (finish : Cpu) : Prop where
  pc : finish.rip = if refuses s.place then rejectedAt s.place.code else s.place.code + 85#64
  sp : finish.regs.rsp = s.place.localBase
  source : finish.regs.rbx = s.place.source
  count : finish.regs.r12 = BitVec.ofNat 64 s.place.input.size
  scratch : finish.regs.r13 = s.place.scratch
  output : finish.regs.r14 = s.place.target
  mem : finish.mem = (saveBankState s.cpu).mem
  live : finish.ms = none
  loaded : ImageLoaded s.place.code finish.mem

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem replay_prefix {s : Invocation} (entry : Entry s) :
    ∃ finish, LocalPath s.place.code s.cpu finish (prefixTrace s) ∧ PrefixResult s finish := by
  let saved := saveBankState s.cpu
  obtain ⟨savedPath, savedImage, start, savedStack⟩ :=
    save_registers entry.wrapperImage entry.running entry.pc entry.separate_prefix
  obtain ⟨args, headerPath, header⟩ := replay_headers savedImage entry.running start
  have sourceWord := entry.save_word (area := s.place.inputHeader)
    (by simp [Placement.borrowed]) (i := 8) (by change 8 + 8 ≤ 24; decide)
  have sourceCount := entry.save_word (area := s.place.inputHeader)
    (by simp [Placement.borrowed]) (i := 16) (by change 16 + 8 ≤ 24; decide)
  simp only [Placement.inputHeader] at sourceWord sourceCount
  have headerRegister : saved.regs.rdi = s.place.header := entry.headerArg
  have source : args.regs.rbx = s.place.source := by
    rw [header.source, headerRegister]
    change s.place.header + saved.mem.readSize .q (s.place.header + 8#64) = _
    rw [sourceWord]
    exact entry.sourcePointer
  have count : args.regs.r12 = BitVec.ofNat 64 s.place.input.size := by
    apply BitVec.eq_of_toNat_eq
    rw [header.count, headerRegister]
    change (saved.mem.readSize .q (s.place.header + 16#64)).toNat = _
    rw [sourceCount, entry.sourceCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := entry.source_length; omega)]
  have scratch : args.regs.r13 = s.place.scratch := header.scratch.trans entry.scratchArg
  have output : args.regs.r14 = s.place.target := header.output.trans entry.targetArg
  have stack : args.regs.rsp = s.place.localBase := by
    rw [header.sp, savedStack, entry.stack, Placement.localBase]
    bv_omega
  have canonicalRefusal : canonical (rejectedAt s.place.code) = true :=
    entry.code_target (region := s.place.wrapper) (by simp [Placement.codeRegions]) (i := 458) (by change 458 < 478; decide)
  have argImage : ImageLoaded s.place.code args.mem := header.memory.symm ▸ savedImage
  obtain ⟨checked, scratchPath, running, memory, regs, checkedPC⟩ :=
    replay_scratch_gate argImage header.live header.pc canonicalRefusal
  have workCap : (args.mem.readSize .q args.regs.r13).toNat = s.place.scratchCapacity := by
    rw [header.memory, scratch]
    have cap := entry.save_word (area := s.place.workspace) (by simp) (i := 0) (by change 8 ≤ max s.place.scratchCapacity 8; exact Nat.le_max_right _ _)
    simp only [Placement.workspace, BitVec.add_zero] at cap
    rw [cap, entry.scratchWord]
  have kept : checked.regs.rbx = s.place.source := by rw [regs, source]
  have size : checked.regs.r12 = BitVec.ofNat 64 s.place.input.size := by rw [regs, count]
  have sp : checked.regs.rsp = s.place.localBase := by rw [regs, stack]
  have work : checked.regs.r13 = s.place.scratch := by rw [regs, scratch]
  have write : checked.regs.r14 = s.place.target := by rw [regs, output]
  have checkedMem : checked.mem = saved.mem := memory.trans header.memory
  have checkedImage : ImageLoaded s.place.code checked.mem := checkedMem.symm ▸ savedImage
  rw [entry.stack] at savedPath
  rw [headerRegister] at headerPath
  rw [scratch] at scratchPath
  have traced := (savedPath.append headerPath).append scratchPath
  by_cases insufficient : s.place.scratchCapacity < scratchBytes
  · refine ⟨checked, ?_, ⟨?_, sp, kept, size, work, write, checkedMem, running, checkedImage⟩⟩
    · simpa only [prefixTrace, insufficient, ite_true, List.append_nil] using traced
    · simpa [workCap, insufficient, refuses] using checkedPC
  · have atOutput : checked.rip = s.place.code + 46#64 := by simpa only [workCap, insufficient, ite_false] using checkedPC
    obtain ⟨finish, path, result⟩ := replay_output_gate checkedImage atOutput running canonicalRefusal
    have capacity : (checked.mem.readSize .q checked.regs.r14).toNat = s.place.outputCapacity := by
      rw [checkedMem, write]
      have cap := entry.save_word (area := s.place.output) (by simp) (i := 0) (by change 8 ≤ max s.place.outputCapacity 8; exact Nat.le_max_right _ _)
      simp only [Placement.output, BitVec.add_zero] at cap
      rw [cap, entry.outputWord]
    have num : checked.regs.r12.toNat = s.place.input.size := by
      rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := entry.source_length; omega)]
    have bound : (needed checked.regs.r12).toNat = SnappyReference.frameBound s.place.input.size := by
      rw [needed_toNat _ (by rw [num]; exact entry.source_length), num]
    rw [capacity, write] at path
    refine ⟨finish, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, result.memory.trans checkedMem,
      result.live, result.memory.symm ▸ checkedImage⟩⟩
    · simpa only [prefixTrace, insufficient, ite_false] using traced.append path
    · simpa only [refuses, insufficient, false_or, capacity, bound] using result.pc
    · exact (result.kept .rsp (by decide) (by decide)).trans sp
    · exact (result.kept .rbx (by decide) (by decide)).trans kept
    · exact (result.kept .r12 (by decide) (by decide)).trans size
    · exact (result.kept .r13 (by decide) (by decide)).trans work
    · exact (result.kept .r14 (by decide) (by decide)).trans write

end Snappy.FrameCompress.X86_64
