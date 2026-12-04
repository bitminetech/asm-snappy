import SnappyProofs.Compress.X86_64PublicationMemory
import SnappyProofs.Compress.X86_64FixedScope

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access ContainsByte spanBytes DataTrace KnownAfter ReadHistory WrittenBytes)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def successTail (p : Placement) : List Access :=
  chunkCheckTrace p.code (p.code + 209#64) ++ publishTrace p.code p.target p.localBase ++
    restoreTrace p.code p.localBase p.caller

def shortTail (p : Placement) : List Access :=
  [.fetch (p.code + 236) 5, .retire (p.code + 241), .fetch (p.code + 241) 2, .retire (p.code + 248)] ++
    restoreTrace p.code p.localBase p.caller

def largeTail (p : Placement) : List Access :=
  [.fetch (p.code + 243) 5, .retire (p.code + 248)] ++ restoreTrace p.code p.localBase p.caller

theorem replay_finish_success {s : Invocation} {cpu : Cpu} {elements : List UInt8}
    (entry : Entry s) (state : LoopState s cpu s.place.input.size elements)
    (scratch : 32776 ≤ s.place.scratchCapacity) :
    ∃ t, Path s.place.code cpu t 17 (successTail s.place) ∧
      ABI s {s with cpu := t} ∧ t.regs.rax = 0#64 ∧
      t.mem.readSize .q s.place.target = s.cpu.mem.readSize .q s.place.target ∧
      t.mem.readSize .q (s.place.target + 8#64) = 24#64 ∧
      outputCount {s with cpu := t} = (producedBytes s.place elements).length ∧
      outputBytes {s with cpu := t} = producedBytes s.place elements ∧
      (∀ a, ¬Writable s a → t.mem.read a = s.cpu.mem.read a) := by
  obtain ⟨checked, test, checkPC, alive, memory, regs⟩ :=
    replay_chunk_check (state.image entry scratch) state.pc state.live (entry.wrapper_target (i := 209) (by decide))
  have nextPC : checked.rip = s.place.code + 209#64 := by
    rw [checkPC, state.regs.count, state.regs.processed]
    simp
  have dest : checked.regs.r14 = s.place.target := by rw [regs]; exact state.regs.target
  have sp : checked.regs.rsp = s.place.localBase := by rw [regs]; exact state.regs.sp
  have outputStores {off : Nat} (bounded : off + 8 ≤ s.place.outputCapacity) :
      ∀ i < 263, ¬ContainsByte (checked.regs.r14 + BitVec.ofNat 64 off) 8 (s.place.code + BitVec.ofNat 64 i) := by
    intro i inside hit
    rw [dest] at hit
    exact entry.separatedTarget s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions])
      _ (bounded_output_slot bounded hit) ⟨i, inside, rfl⟩
  have available := state.capacity
  obtain ⟨published, store, publishedStep⟩ := replay_publish (memory.symm ▸ state.image entry scratch) nextPC
    alive (entry.wrapper_target (i := 248) (by decide)) (outputStores (off := 8) (by omega)) (outputStores (off := 16) (by omega))
  have saved : SavedAt s checked := by
    unfold SavedAt
    rw [memory]
    exact loop_saved entry state scratch
  have untouched := publishedStep.saved entry saved dest (by omega)
  have finalStack : published.regs.rsp = s.place.localBase := by rw [publishedStep.regs]; exact sp
  obtain ⟨final, returned, abi, finalMem, finalStatus⟩ := finish_return entry untouched finalStack publishedStep.image
    publishedStep.pc publishedStep.live
  rw [nextPC] at test
  rw [dest, sp] at store
  have status : final.regs.rax = 0#64 := by rw [finalStatus, publishedStep.regs]; rfl
  have preserveCap := published_cap entry publishedStep dest (by omega)
  have finalCount : publishedLength checked = BitVec.ofNat 64 (producedBytes s.place elements).length := by
    unfold publishedLength
    rw [memory, regs]
    exact result_count state
  obtain ⟨beginningWord, countWord⟩ := published_words entry publishedStep dest (by omega)
  have maxCount : (producedBytes s.place elements).length < 2 ^ 64 := by
    have mapped := entry.mapped s.place.output (by simp)
    change s.place.target.toNat + max s.place.outputCapacity 8 ≤ 2 ^ 47 at mapped
    omega
  have naturalCount : outputCount {s with cpu := final} = (producedBytes s.place elements).length := by
    unfold outputCount
    rw [finalMem, countWord, finalCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt maxCount]
  have output : outputBytes {s with cpu := final} = producedBytes s.place elements := by
    unfold outputBytes
    rw [naturalCount]
    change spanBytes final.mem s.place.body (producedBytes s.place elements).length = _
    rw [finalMem, publishedStep.body_kept entry dest state.capacity, memory, state.contents]
  refine ⟨final, (test.append store).append returned, abi, status, ?_, finalMem.symm ▸ beginningWord,
    naturalCount, output, ?_⟩
  · rw [finalMem, preserveCap, memory]
    exact loop_cap entry state scratch
  · intro addr outside
    have untouchedWord {off : Nat} (start : 8 ≤ off) (bounded : off + 8 ≤ s.place.outputCapacity) :
        ¬ContainsByte (checked.regs.r14 + BitVec.ofNat 64 off) 8 addr := by
      rw [dest]
      exact fun h => outside (writable_output start bounded h)
    rw [finalMem, publishedStep.frame (untouchedWord (off := 8) (by decide) (by omega))
      (untouchedWord (off := 16) (by decide) (by omega)), memory]
    exact (state.memory _ (fun touched => outside (Changed.writable scratch state.capacity touched))).trans
      (saved_outside entry (fun touched => outside (.inl touched)))

theorem replay_finish_large {s : Invocation} (entry : Entry s) {before : Cpu} (front : FrontState s before)
    (pc : before.rip = s.place.code + 243#64) :
    ∃ t, Path s.place.code before t 9 (largeTail s.place) ∧
      ABI s {s with cpu := t} ∧ t.mem = savedMemory s ∧ t.regs.rax = 3#64 := by
  obtain ⟨marked, status, atPC, live, same, regs⟩ := replay_large (front.image entry) front.live pc
  have stable : FrontState s marked := front.withRegs live same
    (fun r x _ => by rw [regs]; cases r <;> first | contradiction | rfl)
  have kept : SavedAt s marked := ⟨fun a _ => congrArg (fun mem => mem.read a) stable.memory,
    fun a _ => congrArg (fun mem => mem.read a) stable.memory⟩
  obtain ⟨done, rest, abi, mem, res⟩ := finish_return entry kept stable.sp (stable.image entry) atPC live
  exact ⟨done, status.append rest, abi, mem.trans stable.memory, res.trans (by rw [regs]; rfl)⟩

theorem replay_finish_short {s : Invocation} (entry : Entry s) {before : Cpu} (front : FrontState s before)
    (pc : before.rip = s.place.code + 236#64) :
    ∃ t, Path s.place.code before t 10 (shortTail s.place) ∧
      ABI s {s with cpu := t} ∧ t.mem = savedMemory s ∧ t.regs.rax = 1#64 := by
  obtain ⟨marked, status, atPC, live, same, regs⟩ := replay_short (front.image entry) front.live pc
    (entry.wrapper_target (i := 248) (by decide))
  have stable : FrontState s marked := front.withRegs live same
    (fun r x _ => by rw [regs]; cases r <;> first | contradiction | rfl)
  have kept : SavedAt s marked := ⟨fun a _ => congrArg (fun mem => mem.read a) stable.memory,
    fun a _ => congrArg (fun mem => mem.read a) stable.memory⟩
  obtain ⟨done, rest, abi, mem, res⟩ := finish_return entry kept stable.sp (stable.image entry) atPC live
  exact ⟨done, status.append rest, abi, mem.trans stable.memory, res.trans (by rw [regs]; rfl)⟩

end Snappy.Compress.X86_64
