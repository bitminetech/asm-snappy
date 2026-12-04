import SnappyProofs.Compress.X86_64Prologue
import SnappyProofs.Compress.X86_64OutputGate
import SnappyProofs.Compress.X86_64Chunk

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Site Extent ContainsByte saveBankState stackPrivate
  stack_slot saves_only_stack saves_preserve_word)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def savedMemory (s : Invocation) : Mem := (saveBankState s.cpu).mem

theorem private_stack_in_frame {s : Invocation} (entry : Entry s) {a : Val}
    (hit : stackPrivate s.cpu a) : s.place.stack.contains a := by
  let r := slice s.place.stack 96 56
  have offset : s.cpu.regs.rsp - 56#64 = r.base := by
    rw [entry.stack]
    change s.place.entryStack - 56#64 = s.place.entryStack - 152#64 + 96#64
    bv_omega
  change ContainsByte (s.cpu.regs.rsp - 56#64) 56 a at hit
  rw [offset] at hit
  exact slice_contains (offset := 96) (by change 96 + 56 ≤ 152; decide) hit

theorem saved_outside {s : Invocation} (entry : Entry s) {a : Val}
    (outside : ¬s.place.stack.contains a) : (savedMemory s).read a = s.cpu.mem.read a :=
  saves_only_stack _ _ (fun inside => outside (private_stack_in_frame entry inside))

theorem saved_words {s : Invocation} (entry : Entry s) {addr : Val} {region : Extent}
    (apart : s.place.stack.separate region) (contained : ∀ i < 8, region.contains (addr + BitVec.ofNat 64 i)) :
    (savedMemory s).readSize .q addr = s.cpu.mem.readSize .q addr :=
  Snappy.CompressBlock.X86_64.readWord_stable (fun i wide => saved_outside entry
    (fun inside => apart _ inside (contained i wide)))

theorem saved_header_offset {s : Invocation} (entry : Entry s) :
    (savedMemory s).readSize .q (s.place.header + 8#64) = s.cpu.mem.readSize .q (s.place.header + 8#64) := by
  apply saved_words entry (entry.separatedStack s.place.inputHeader (by simp [Placement.borrowed]))
  intro i wide
  exact slice_contains (parent := s.place.inputHeader) (offset := 8) (by change 8 + 8 ≤ 24; decide) ⟨i, wide, rfl⟩

theorem saved_header_count {s : Invocation} (entry : Entry s) :
    (savedMemory s).readSize .q (s.place.header + 16#64) = s.cpu.mem.readSize .q (s.place.header + 16#64) := by
  apply saved_words entry (entry.separatedStack s.place.inputHeader (by simp [Placement.borrowed]))
  intro i wide
  exact slice_contains (parent := s.place.inputHeader) (offset := 16) (by change 16 + 8 ≤ 24; decide) ⟨i, wide, rfl⟩

theorem saved_scratch_word {s : Invocation} (entry : Entry s) :
    ((savedMemory s).readSize .q s.place.scratch).toNat = s.place.scratchCapacity := by
  rw [saved_words entry (entry.separatedStack s.place.workspace (by simp)), entry.scratchWord]
  exact fun i wide => ⟨i, Nat.lt_of_lt_of_le wide (Nat.le_max_right _ _), rfl⟩

theorem saved_output_word {s : Invocation} (entry : Entry s) :
    ((savedMemory s).readSize .q s.place.target).toNat = s.place.outputCapacity := by
  rw [saved_words entry (entry.separatedStack s.place.output (by simp)), entry.outputWord]
  exact fun i wide => ⟨i, Nat.lt_of_lt_of_le wide (Nat.le_max_right _ _), rfl⟩

theorem savedLink {s : Invocation} (entry : Entry s) :
    (savedMemory s).readSize .q s.place.entryStack = s.place.caller := by
  rw [saved_words entry (entry.separatedStack s.place.returnSlot (by simp [Placement.borrowed])), entry.returnWord]
  exact fun i wide => ⟨i, wide, rfl⟩

structure FrontState (s : Invocation) (cpu : Cpu) : Prop where
  live : cpu.ms = none
  sp : cpu.regs.rsp = s.place.localBase
  count : cpu.regs.r12.toNat = s.place.input.size
  source : cpu.regs.rbx = s.place.source
  scratch : cpu.regs.r13 = s.place.scratch
  output : cpu.regs.r14 = s.place.target
  memory : cpu.mem = savedMemory s

theorem FrontState.withRegs {s : Invocation} {a b : Cpu} (prior : FrontState s a)
    (live : b.ms = none) (mem : b.mem = a.mem)
    (regs : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → b.regs.get r = a.regs.get r) :
    FrontState s b := by
  refine ⟨live, ?_, ?_, ?_, ?_, ?_, mem.trans prior.memory⟩
  · exact (regs .rsp (by decide) (by decide)).trans prior.sp
  · exact (congrArg BitVec.toNat (regs .r12 (by decide) (by decide))).trans prior.count
  · exact (regs .rbx (by decide) (by decide)).trans prior.source
  · exact (regs .r13 (by decide) (by decide)).trans prior.scratch
  · exact (regs .r14 (by decide) (by decide)).trans prior.output

theorem FrontState.image {s : Invocation} {cpu : Cpu} (front : FrontState s cpu) (entry : Entry s) :
    ImageLoaded s.place.code cpu.mem :=
  reads_stay_wrapper entry.wrapperImage (fun a accessed => by
    rw [front.memory]
    exact saved_outside entry (fun inside => entry.separatedStack s.place.wrapper
      (by simp [Placement.borrowed, Placement.codeRegions]) a inside accessed))

theorem FrontState.raw_image {s : Invocation} {cpu : Cpu} (front : FrontState s cpu) (entry : Entry s) :
    Snappy.CompressBlock.X86_64.ImageLoaded (blockBase s.place.code) cpu.mem :=
  reads_stay_encoder entry.encoderImage (fun a accessed => by
    rw [front.memory]
    exact saved_outside entry (fun inside => entry.separatedStack s.place.encoder
      (by simp [Placement.borrowed, Placement.codeRegions]) a inside accessed))

def frontTrace (p : Placement) : List Access :=
  bankTrace p.code p.entryStack ++ headerTrace p.code p.header

theorem replay_front {s : Invocation} (entry : Entry s) :
    ∃ t, Path s.place.code s.cpu t 12 (frontTrace s.place) ∧
      t.rip = s.place.code + 32#64 ∧ FrontState s t := by
  have apart : StackSeparate s.place.code s.cpu.regs.rsp := by
    intro i width push fits j lane collide
    apply entry.separatedStack s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions])
      (s.place.code + BitVec.ofNat 64 i)
    · rw [collide]
      exact private_stack_in_frame entry (stack_slot (by omega : push < 7) lane)
    · exact ⟨i, width, rfl⟩
  obtain ⟨first, image, pc, sp⟩ := save_registers entry.wrapperImage entry.running entry.pc apart
  have live : (saveBankState s.cpu).ms = none := entry.running
  obtain ⟨after, second, info⟩ := replay_headers image live pc
  have regHeader : (saveBankState s.cpu).regs.rdi = s.place.header := entry.headerArg
  have regScratch : (saveBankState s.cpu).regs.rsi = s.place.scratch := entry.scratchArg
  have regOutput : (saveBankState s.cpu).regs.rdx = s.place.target := entry.targetArg
  rw [entry.stack] at first
  rw [regHeader] at second
  refine ⟨after, first.append second, info.pc, ⟨info.live, ?_, ?_, ?_, ?_, ?_, info.memory⟩⟩
  · rw [info.sp, sp, entry.stack, Placement.localBase]; bv_omega
  · rw [info.count, regHeader]
    change ((savedMemory s).readSize .q (s.place.header + 16#64)).toNat = _
    rw [saved_header_count entry, entry.sourceCount]
  · rw [info.source, regHeader]
    change s.place.header + (savedMemory s).readSize .q (s.place.header + 8#64) = _
    rw [saved_header_offset entry, entry.sourcePointer]
  · exact info.scratch.trans regScratch
  · exact info.output.trans regOutput

end Snappy.Compress.X86_64
