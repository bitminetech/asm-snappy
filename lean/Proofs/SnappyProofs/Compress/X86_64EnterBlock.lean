import SnappyProofs.Compress.X86_64LoopState

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Extent ContainsByte tightOutput DataTrace)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def chunkSetupTrace (p : Placement) : List Access :=
  chunkCheckTrace p.code (p.code + 155#64) ++ chunkLimitTrace p.code ++ argsTrace p.code p.localBase

structure BlockStart (s : Invocation) (loop prep ready : Cpu)
    (position : Nat) (elements : List UInt8) : Prop where
  args : EncoderArgs s.place.code prep ready
  regs : LoopRegs s.place prep position
  size : prep.regs.rax = BitVec.ofNat 64 (chunkSize s.place position)
  beforeMemory : prep.mem = loop.mem
  layout : EncoderLayout s ready position (chunkSize s.place position) (producedBytes s.place elements).length
  input : ∀ i b, s.place.input.toList[i]? = some b →
    ready.mem.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec

theorem prepare_chunk {s : Invocation} {cpu : Cpu} {position : Nat} {elements : List UInt8}
    (entry : Entry s) (state : LoopState s cpu position elements) (more : position < s.place.input.size)
    (scratch : 32776 ≤ s.place.scratchCapacity) (capacity : s.place.required ≤ s.place.outputCapacity) :
    ∃ prep ready, Path s.place.code cpu ready 15 (chunkSetupTrace s.place) ∧
      BlockStart s cpu prep ready position elements := by
  obtain ⟨next, check, nextPC, nextLive, nextMem, nextRegs⟩ :=
    replay_chunk_check (state.image entry scratch) state.pc state.live (entry.wrapper_target (i := 209) (by decide))
  have nextLoop : LoopRegs s.place next position :=
    state.regs.from_agree (fun r _ _ => congrArg (fun rs => rs.get r) nextRegs.symm)
  have entered : next.rip = s.place.code + 155#64 := by
    rw [nextPC, state.regs.count, state.regs.processed]
    simp [Nat.not_le.mpr more]
  have pending : next.regs.r15.toNat < next.regs.r12.toNat := by
    rw [nextLoop.processed, nextLoop.count]
    exact more
  obtain ⟨prep, dispatch, prepPC, prepLive, prepMem, selected, preserved⟩ := replay_chunk_limit
    (nextMem.symm ▸ state.image entry scratch) entered nextLive pending
  have prepLoop : LoopRegs s.place prep position :=
    nextLoop.from_agree (fun r x y => (preserved r x y).symm)
  have size : prep.regs.rax = BitVec.ofNat 64 (chunkSize s.place position) := by
    rw [selected, chunkWidth, nextLoop.count, nextLoop.processed, chunkSize]
  have memory : prep.mem = cpu.mem := prepMem.trans nextMem
  have away (slot : Nat) (whole : slot + 8 ≤ 40) :
      ∀ i < 263, ¬ContainsByte (prep.regs.rsp + BitVec.ofNat 64 slot) 8 (s.place.code + BitVec.ofNat 64 i) := by
    intro i width hit
    rw [prepLoop.sp] at hit
    exact entry.work_disjoint (region := s.place.wrapper) (by simp [Placement.borrowed, Placement.codeRegions])
      _ (local_word_in_work whole hit) ⟨i, width, rfl⟩
  obtain ⟨ready, call, args⟩ := replay_encoder_args (memory.symm ▸ state.image entry scratch)
    prepPC prepLive entry.encoder_target (away 8 (by decide)) (away 16 (by decide))
  have available := state.bound
  rw [ite_eq_left more] at available
  have layout := args.layout entry prepLoop more size (memory.symm ▸ state.cursor) scratch
    (chunk_room state.processed available capacity) (memory.symm ▸ state.raw_image entry scratch)
  have input : ∀ i b, s.place.input.toList[i]? = some b →
      ready.mem.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec := by
    intro i b listed
    have inside : s.place.payload.contains (s.place.source + BitVec.ofNat 64 i) := by
      have index := (List.getElem?_eq_some_iff.mp listed).choose
      have width : s.place.input.toList.length = s.place.input.size := by
        rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
      rw [width] at index
      exact ⟨i, index, rfl⟩
    have untouched : ¬s.place.workingStack.contains (s.place.source + BitVec.ofNat 64 i) :=
      fun store => entry.work_disjoint (region := s.place.payload) (by simp [Placement.borrowed]) _ store inside
    rw [args.unchanged_away prepLoop.sp untouched, memory]
    exact state.source_data entry scratch i b listed
  rw [entered] at check
  rw [prepLoop.sp] at call
  exact ⟨prep, ready, check.append (dispatch.append call), ⟨args, prepLoop, size, memory, layout, input⟩⟩

theorem chunk_setup_data {s : Invocation} :
    DataTrace (fun _ => False) (Writable s) (chunkSetupTrace s.place) := by
  unfold chunkSetupTrace
  refine DataTrace.append (DataTrace.append ?_ ?_) (args_no_reads (s := s))
  · intro event member
    simp only [chunkCheckTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> trivial
  · intro event member
    simp only [chunkLimitTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

end Snappy.Compress.X86_64
