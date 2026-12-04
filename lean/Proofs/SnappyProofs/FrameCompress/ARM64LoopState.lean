import SnappyProofs.FrameCompress.ARM64Select
import SnappyProofs.FrameCompress.ARM64Advance

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (StackReadable StackSaved)

structure LoopReady (initial : Invocation) (current : State) (position dst : Nat) : Prop where
  pc : current.pc = initial.place.code + 152#64
  running : current.status = .Running
  sp : current.sp = stackFloor initial.cpu
  source : current.readReg64 .x19 = initial.place.source.base
  total : (current.readReg64 .x20).toNat = initial.place.input.size
  scratch : current.readReg64 .x21 = initial.place.scratch.base
  target : current.readReg64 .x22 = initial.place.target.base
  cursor : current.readReg64 .x23 = BitVec.ofNat 64 position
  output : current.readReg64 .x24 = targetOffset initial.place dst
  work : current.readReg64 .x26 = initial.place.scratch.base + BitVec.ofNat 64 blockOffset
  stack : StackReadable current.mem current.sp
  saved : StackSaved initial.cpu current.mem
  immutable : Protected initial current.mem
  owned : scratchBytes ≤ initial.place.scratchCapacity
  processed : position ≤ initial.place.input.size
  room : dst + SnappyReference.frameBound (initial.place.input.size - position) ≤ initial.place.outputCapacity + 10

def nextWidth (s : Invocation) (position : Nat) : Nat :=
  min (s.place.input.size - position) EthLib.Networking.Snappy.maxChunkLength

theorem LoopReady.case_more_observed {s : Invocation} {cpu : State} {position dst : Nat} (entry : Entry s)
    (loop : LoopReady s cpu position dst) (more : position < s.place.input.size) :
    ∃ body, LocalPath s.place.code 6 (Schedule.chunkGate s.place.code false) cpu body ∧
      ChunkWork s body position (nextWidth s position) ∧ body.readReg64 .x24 = targetOffset s.place dst ∧
      body.mem = cpu.mem ∧ (∀ i : BitVec 5, i ≠ 9#5 → i ≠ 25#5 → body.readReg64 (.gpr i) = cpu.readReg64 (.gpr i)) := by
  have guard : ¬(cpu.readReg64 .x20).toNat ≤ (cpu.readReg64 .x23).toNat := by
    rw [loop.total, loop.cursor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := entry.input_size; omega)]
    omega
  obtain ⟨body, path, pc, width, mem, sp, live, regs⟩ :=
    replay_chunk_gate_observed (loop.immutable.wrapper_image entry) loop.running loop.pc
  simp only [guard, ite_false, decide_false] at path pc width
  have widthValue : (body.readReg64 .x25).toNat = nextWidth s position := by
    rw [width, loop.total, loop.cursor, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := entry.input_size; omega)]
    rfl
  have ⟨positive, maximum, fits⟩ := next_chunk more
  have c : body.readReg64 .x25 = BitVec.ofNat 64 (nextWidth s position) := by
    apply BitVec.eq_of_toNat_eq
    rw [widthValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have bound : nextWidth s position ≤ 65536 := maximum
      omega)]
  have frame : body.sp = stackFloor s.cpu := sp.trans loop.sp
  have reads : StackReadable body.mem body.sp := by rw [sp, mem]; exact loop.stack
  have immutable : Protected s body.mem := mem ▸ loop.immutable
  exact ⟨body, path, ⟨⟨pc, live.trans loop.running, immutable.wrapper_image entry, frame,
    reads, (regs 19 (by decide) (by decide)).trans loop.source, (regs 23 (by decide) (by decide)).trans loop.cursor,
    c, immutable, fits⟩, (regs 21 (by decide) (by decide)).trans loop.scratch,
    (regs 26 (by decide) (by decide)).trans loop.work, maximum, loop.owned⟩,
    (regs 24 (by decide) (by decide)).trans loop.output, mem, regs⟩

theorem LoopReady.case_done_observed {s : Invocation} {cpu : State} {position dst : Nat} (entry : Entry s)
    (loop : LoopReady s cpu position dst) (none : ¬position < s.place.input.size) :
    ∃ body, LocalPath s.place.code 2 (Schedule.chunkGate s.place.code true) cpu body ∧ body.pc = s.place.code + 424#64 ∧
      body.mem = cpu.mem ∧ body.status = cpu.status ∧ body.sp = cpu.sp ∧
      body.readReg64 .x22 = cpu.readReg64 .x22 ∧ body.readReg64 .x24 = cpu.readReg64 .x24 := by
  have guard : (cpu.readReg64 .x20).toNat ≤ (cpu.readReg64 .x23).toNat := by
    rw [loop.total, loop.cursor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have := loop.processed
      have := entry.input_size
      omega)]
    omega
  obtain ⟨body, path, pc, _, mem, sp, live, regs⟩ :=
    replay_chunk_gate_observed (loop.immutable.wrapper_image entry) loop.running loop.pc
  simp only [guard, ite_true, decide_true] at path pc
  exact ⟨body, path, pc, mem, live, sp, regs 22 (by decide) (by decide), regs 24 (by decide) (by decide)⟩

theorem LoopReady.chunk_room {s : Invocation} {cpu : State} {position dst : Nat}
    (loop : LoopReady s cpu position dst) (more : position < s.place.input.size) :
    dst + 8 + nextWidth s position ≤ s.place.outputCapacity := by
  have room := loop.room
  have consume := frame_bound_step (by omega : 0 < s.place.input.size - position)
  rw [consume] at room
  change dst + 8 + min (s.place.input.size - position) EthLib.Networking.Snappy.maxChunkLength ≤ s.place.outputCapacity
  have minRoom : 10 ≤ SnappyReference.frameBound
      (s.place.input.size - position - min (s.place.input.size - position) EthLib.Networking.Snappy.maxChunkLength) := by
    unfold SnappyReference.frameBound
    rw [show EthLib.Networking.Snappy.streamIdentifier.length = 10 from rfl]
    omega
  omega

theorem LoopReady.case_more {s : Invocation} {cpu : State} {position dst : Nat} (entry : Entry s)
    (loop : LoopReady s cpu position dst) (more : position < s.place.input.size) :
    ∃ body trace, LocalPath s.place.code 6 trace cpu body ∧
      ChunkWork s body position (nextWidth s position) ∧ body.readReg64 .x24 = targetOffset s.place dst ∧
      body.mem = cpu.mem ∧ (∀ i : BitVec 5, i ≠ 9#5 → i ≠ 25#5 → body.readReg64 (.gpr i) = cpu.readReg64 (.gpr i)) := by
  obtain ⟨body, path, facts, output, memory, regs⟩ := LoopReady.case_more_observed entry loop more
  exact ⟨body, _, path, facts, output, memory, regs⟩

theorem LoopReady.case_done {s : Invocation} {cpu : State} {position dst : Nat} (entry : Entry s)
    (loop : LoopReady s cpu position dst) (none : ¬position < s.place.input.size) :
    ∃ body trace, LocalPath s.place.code 2 trace cpu body ∧ body.pc = s.place.code + 424#64 ∧
      body.mem = cpu.mem ∧ body.status = cpu.status ∧ body.sp = cpu.sp ∧
      body.readReg64 .x22 = cpu.readReg64 .x22 ∧ body.readReg64 .x24 = cpu.readReg64 .x24 := by
  obtain ⟨body, path, pcEnd, mem, live, stack, target, output⟩ := LoopReady.case_done_observed entry loop none
  exact ⟨body, _, path, pcEnd, mem, live, stack, target, output⟩

end Snappy.FrameCompress.ARM64
