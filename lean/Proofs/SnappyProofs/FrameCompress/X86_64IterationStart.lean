import SnappyProofs.FrameCompress.X86_64Loop
import SnappyProofs.FrameCompress.X86_64ChecksumPhase

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access)

theorem LoopReady.to_checksum {s : Invocation} {cpu : Cpu} {position cursor : Nat}
    (entry : Entry s) (state : LoopReady s cpu position cursor) (more : position < s.place.input.size) :
    ∃ ready, LocalPath s.place.code cpu ready (chunkCheckTrace s.place.code ++ chunkLimitTrace s.place.code) ∧
      BeforeChecksum s ready position (nextWidth s position) ∧ ready.mem = cpu.mem ∧
      ready.regs.r12 = cpu.regs.r12 ∧ ready.regs.r14 = cpu.regs.r14 ∧ ready.regs.rbp = cpu.regs.rbp := by
  have target : canonical (s.place.code + 432#64) = true :=
    entry.code_target (region := s.place.wrapper) (by simp [Placement.codeRegions]) (i := 432) (by change 432 < 478; decide)
  obtain ⟨checked, first, pc, live, mem, regs⟩ := replay_chunk_check state.wrapper state.pc state.live target
  have missed : ¬s.place.input.size ≤ position := by omega
  have proceed : checked.rip = s.place.code + 125#64 := by
    simpa only [state.count, state.offset, missed, ite_false] using pc
  have load : ImageLoaded s.place.code checked.mem := mem.symm ▸ state.wrapper
  have continues : checked.regs.r15.toNat < checked.regs.r12.toNat := by rw [regs, state.offset, state.count]; exact more
  obtain ⟨ready, second, atReady, running, unchanged, width, kept⟩ :=
    replay_chunk_limit load proceed live continues
  have size : chunkWidth checked = nextWidth s position := by
    unfold chunkWidth nextWidth remaining
    rw [regs, state.count, state.offset]
  have compute : ready.regs.rax.toNat = nextWidth s position := by
    rw [width, size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    unfold nextWidth
    have maxWidth := Nat.min_le_right (remaining s position) 65536
    omega
  have stable : ready.mem = cpu.mem := unchanged.trans mem
  have reg (r : GPR) (outside : r ≠ .rax) (other : r ≠ .rcx) : ready.regs.get r = cpu.regs.get r :=
    (kept r outside other).trans (congrArg (fun reg => reg.get r) regs)
  refine ⟨ready, first.append second, ⟨atReady, running, ?_, ?_, ?_, compute, ?_, stable.symm ▸ state.wrapper,
    stable.symm ▸ state.crc, stable.symm ▸ state.encoder, stable.symm ▸ state.sourceBytes, ?_,
    nextWidth_fits state.processed, state.scratchRoom⟩, stable,
    reg .r12 (by decide) (by decide), reg .r14 (by decide) (by decide), reg .rbp (by decide) (by decide)⟩
  · exact (reg .rsp (by decide) (by decide)).trans state.stack
  · exact (reg .rbx (by decide) (by decide)).trans state.source
  · apply BitVec.eq_of_toNat_eq
    have kept := congrArg BitVec.toNat (reg .r15 (by decide) (by decide))
    have total := entry.source_length
    have fits := state.processed
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact kept.trans state.offset
  · exact (reg .r13 (by decide) (by decide)).trans state.scratch
  · exact Nat.min_le_right ..

end Snappy.FrameCompress.X86_64
