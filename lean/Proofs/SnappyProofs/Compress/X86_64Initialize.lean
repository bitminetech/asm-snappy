import SnappyProofs.Compress.X86_64LoopState
import SnappyProofs.CompressBlock.X86_64WriteSpan

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Extent ContainsByte WriteSpan DataTrace
  spanBytes spanBytes_eq_of_reads read_saved_word preserve_read_outside_writeN)

set_option maxRecDepth 32768
set_option maxHeartbeats 14000000

theorem storeGroups_span (m : Mem) (addr : Val) (bytes : List UInt8)
    (range : bytes.length ≤ 2 ^ 64) :
    WriteSpan m (storeGroups m addr bytes) addr bytes := by
  induction bytes generalizing m addr with
  | nil => exact WriteSpan.nil _ _
  | cons byte tail ih =>
    have rest := ih (m.write addr byte.toBitVec) (addr + 1#64) (by simp only [List.length_cons] at range; omega)
    have head : WriteSpan m (m.write addr byte.toBitVec) addr [byte] := by
      simpa using WriteSpan.byte m addr byte.toBitVec
    exact head.append rest (by simp only [List.length_cons, List.length_nil] at range ⊢; omega)

def initTrace (p : Placement) : List Access :=
  [.fetch (p.code + 102#64) 4, .retire (p.code + 106#64),
   .fetch (p.code + 106#64) 3, .retire (p.code + 109#64)] ++
  varintTrace p.code p.body p.input.size 5 ++
  [.fetch (p.code + 143#64) 4, .write p.localBase 8, .retire (p.code + 147#64),
   .fetch (p.code + 147#64) 3, .retire (p.code + 150#64)]

theorem replay_initialize {s : Invocation} {before : Cpu} (entry : Entry s)
    (front : FrontState s before) (pc : before.rip = s.place.code + 102#64)
    (fits : s.place.input.size < 2 ^ 32)
    (capacity : s.place.required ≤ s.place.outputCapacity) :
    ∃ t n, Path s.place.code before t n (initTrace s.place) ∧
      n ≤ 44 ∧ LoopState s t 0 [] := by
  obtain ⟨init, readyPC, beforeMem, readyLive, readyRegs⟩ :=
    replay_prepare_preamble (front.image entry) pc front.live
  let prepared := preparePreamble before
  have count : prepared.regs.rax.toNat = s.place.input.size := by
    change before.regs.r12.toNat = _
    exact front.count
  have cursor : prepared.regs.rdi = s.place.body := by
    change before.regs.r14 + 24#64 = _
    rw [front.output]
    rfl
  have away : ∀ off < 263, ∀ i < 5,
      s.place.code + BitVec.ofNat 64 off ≠ prepared.regs.rdi + BitVec.ofNat 64 i := by
    intro off ho i hi collision
    have code : s.place.wrapper.contains (s.place.code + BitVec.ofNat 64 off) := ⟨off, ho, rfl⟩
    have capacityEnough : 24 + i + 1 ≤ s.place.outputCapacity := by
      unfold Placement.required SnappyReference.blockBound at capacity
      omega
    have unit : ContainsByte (s.place.bodyAt i) 1 (prepared.regs.rdi + BitVec.ofNat 64 i) := by
      rw [cursor, body_starts]
      exact ⟨0, by decide, by simp⟩
    have dest := body_extent capacityEnough unit
    exact entry.separatedTarget s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions])
      _ dest (collision ▸ code)
  obtain ⟨coded, n, encoded, bounded, form⟩ := replay_varint_loop 5
    (by rw [count]; omega) (by decide) (beforeMem.symm ▸ front.image entry) readyPC readyLive
    (entry.wrapper_target (i := 109) (by decide)) (entry.wrapper_target (i := 138) (by decide)) away
  have knownRegs (r : GPR) (x : r ≠ .rax) (y : r ≠ .rdx) (z : r ≠ .rdi) :
      coded.regs.get r = before.regs.get r := by
    refine (form.kept r x y z).trans ?_
    change (preparePreamble before).regs.get r = _
    rw [readyRegs]
    cases r <;> first | contradiction | rfl
  have codedSP : coded.regs.rsp = s.place.localBase := by
    exact (knownRegs .rsp (by decide) (by decide) (by decide)).trans front.sp
  have next : coded.regs.rdi = s.place.bodyAt (prefixBytes s.place).length := by
    rw [form.pointer, cursor, count, ← prefixBytes, body_starts]
  have initialWrite : WriteSpan (savedMemory s) coded.mem s.place.body (prefixBytes s.place) := by
    have memory := form.output
    rw [beforeMem, front.memory, cursor, count, ← prefixBytes] at memory
    rw [memory]
    exact storeGroups_span _ _ _ (by have := prefix_length s.place; omega)
  have separate : ∀ i < 263, ¬ContainsByte coded.regs.rsp 8 (s.place.code + BitVec.ofNat 64 i) := by
    intro i width conflict
    rw [codedSP] at conflict
    apply entry.work_disjoint (region := s.place.wrapper) (by simp [Placement.borrowed, Placement.codeRegions])
      (s.place.code + BitVec.ofNat 64 i) (local_word_in_work (i := 0) (by decide) (by simpa using conflict))
    exact ⟨i, width, rfl⟩
  obtain ⟨t, opened, tPC, tLive, tMem, tRegs⟩ :=
    replay_start_loop form.loaded form.pc form.live separate
  rw [codedSP] at opened
  rw [cursor, count] at encoded
  have budget : (prefixBytes s.place).length ≤
      if 0 < s.place.input.size then intermediateBudget 0 else SnappyReference.blockBound s.place.input.size := by
    have maxPrefix := prefix_length s.place
    split
    · exact maxPrefix
    · unfold SnappyReference.blockBound
      omega
  have capacityNow : 24 + (prefixBytes s.place).length ≤ s.place.outputCapacity := by
    unfold Placement.required SnappyReference.blockBound at capacity
    have maxPrefix := prefix_length s.place
    omega
  have boundHeader : (producedBytes s.place []).length = (prefixBytes s.place).length := by simp [producedBytes]
  refine ⟨t, 2 + (n + 2), ?_, by omega, ⟨tPC, tLive, ?_, ?_, ?_, ?_, Nat.zero_le _, ?_, ?_, ?_⟩⟩
  · simpa [initTrace, List.append_assoc] using init.append (encoded.append opened)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [tRegs]
      exact codedSP
    · rw [tRegs]
      exact (knownRegs .rbx (by decide) (by decide) (by decide)).trans front.source
    · rw [tRegs]
      exact (congrArg BitVec.toNat (knownRegs .r12 (by decide) (by decide) (by decide))).trans front.count
    · rw [tRegs]
      exact (knownRegs .r13 (by decide) (by decide) (by decide)).trans front.scratch
    · rw [tRegs]
      exact (knownRegs .r14 (by decide) (by decide) (by decide)).trans front.output
    · rw [tRegs]
      rfl
  · rw [tMem, codedSP, read_saved_word, next, boundHeader]
  · rw [boundHeader]
    rw [show producedBytes s.place [] = prefixBytes s.place by simp [producedBytes]]
    apply Eq.trans _ initialWrite.contents
    apply spanBytes_eq_of_reads
    intro i inside
    have inBody : ContainsByte s.place.body (prefixBytes s.place).length (s.place.body + BitVec.ofNat 64 i) :=
      ⟨i, inside, rfl⟩
    have inTarget := body_extent (written := 0) (by simpa using capacityNow)
      (by simpa [Placement.bodyAt, Placement.body] using inBody)
    rw [tMem, codedSP]
    apply preserve_read_outside_writeN
    intro stack
    exact entry.separatedStack s.place.output (by simp) (s.place.body + BitVec.ofNat 64 i)
      (stack_work_contains (local_word_in_work (p := s.place) (i := 0) (by decide)
        (by simpa only [BitVec.add_zero, Size.bytes] using stack)))
      inTarget
  · simpa [inputPrefix] using Chunks.nil
  · rwa [boundHeader]
  · rwa [boundHeader]
  · intro a outside
    rw [boundHeader] at outside
    have untouched : ¬ContainsByte s.place.localBase 8 a :=
      fun stack => outside (.inl (local_word_in_work (i := 0) (by decide) (by simpa using stack)))
    rw [tMem, codedSP]
    exact (preserve_read_outside_writeN _ _ _ _ _ untouched).trans
      (initialWrite.outside _ (fun hit => outside (.inr (.inr hit))))

end Snappy.Compress.X86_64
