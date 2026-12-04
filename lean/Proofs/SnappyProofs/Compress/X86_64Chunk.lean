import SnappyProofs.Compress.X86_64Work
import SnappyProofs.Compress.X86_64ChunkGate

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Extent ContainsByte outputBase sourceLength tightOutput
  callRetirementBound)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def chunkSize (p : Placement) (position : Nat) : Nat :=
  min (p.input.size - position) 65536

theorem chunk_positive {p : Placement} {position : Nat} (remaining : position < p.input.size) :
    0 < chunkSize p position := by
  unfold chunkSize
  omega

theorem chunk_fits {p : Placement} {position : Nat} (remaining : position ≤ p.input.size) :
    position + chunkSize p position ≤ p.input.size := by
  unfold chunkSize
  omega

def intermediateBudget (position : Nat) : Nat :=
  position + position / 15 + position / 65536 + 5

theorem chunk_room {p : Placement} {position written : Nat} (remaining : position ≤ p.input.size)
    (budget : written ≤ intermediateBudget position)
    (capacity : 24 + SnappyReference.blockBound p.input.size ≤ p.outputCapacity) :
    24 + written + tightOutput (chunkSize p position) ≤ p.outputCapacity := by
  have fit := chunk_fits remaining
  have allowance : position / 15 + position / 65536 ≤ position / 6 := by omega
  have division : position / 6 + chunkSize p position / 6 ≤ p.input.size / 6 := by omega
  unfold SnappyReference.blockBound at capacity
  unfold intermediateBudget at budget
  unfold tightOutput
  omega

structure LoopRegs (p : Placement) (cpu : Cpu) (position : Nat) : Prop where
  sp : cpu.regs.rsp = p.localBase
  source : cpu.regs.rbx = p.source
  count : cpu.regs.r12.toNat = p.input.size
  scratch : cpu.regs.r13 = p.scratch
  target : cpu.regs.r14 = p.target
  processed : cpu.regs.r15.toNat = position

theorem LoopRegs.from_agree {p : Placement} {a b : Cpu} {position : Nat} (before : LoopRegs p a position)
    (agree : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → a.regs.get r = b.regs.get r) :
    LoopRegs p b position := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (agree .rsp (by decide) (by decide)).symm.trans before.sp
  · exact (agree .rbx (by decide) (by decide)).symm.trans before.source
  · exact (congrArg BitVec.toNat (agree .r12 (by decide) (by decide))).symm.trans before.count
  · exact (agree .r13 (by decide) (by decide)).symm.trans before.scratch
  · exact (agree .r14 (by decide) (by decide)).symm.trans before.target
  · exact (congrArg BitVec.toNat (agree .r15 (by decide) (by decide))).symm.trans before.processed

theorem Entry.wrapper_target {s : Invocation} (entry : Entry s) {i : Nat} (fits : i < 263) :
    canonical (s.place.code + BitVec.ofNat 64 i) = true :=
  entry.code_target (region := s.place.wrapper) (by simp [Placement.codeRegions]) fits

theorem Entry.encoder_target {s : Invocation} (entry : Entry s) :
    canonical (blockBase s.place.code) = true := by
  have atEntry := entry.code_target (region := s.place.encoder) (i := 0) (by simp [Placement.codeRegions]) (by change 0 < 864; decide)
  simpa [Placement.encoder] using atEntry

theorem EncoderArgs.layout {s : Invocation} {before ready : Cpu} {position written : Nat}
    (entry : Entry s) (a : EncoderArgs s.place.code before ready) (regs : LoopRegs s.place before position)
    (more : position < s.place.input.size)
    (width : before.regs.rax = BitVec.ofNat 64 (chunkSize s.place position))
    (cursor : before.mem.readSize .q s.place.localBase = s.place.bodyAt written)
    (scratch : 32776 ≤ s.place.scratchCapacity)
    (room : 24 + written + tightOutput (chunkSize s.place position) ≤ s.place.outputCapacity)
    (loaded : Snappy.CompressBlock.X86_64.ImageLoaded (blockBase s.place.code) before.mem) :
    EncoderLayout s ready position (chunkSize s.place position) written := by
  have image : Snappy.CompressBlock.X86_64.ImageLoaded (blockBase s.place.code) ready.mem :=
    reads_stay_encoder loaded (fun _ hit => a.unchanged_away regs.sp
      (fun touch => entry.work_disjoint (region := s.place.encoder)
        (by simp [Placement.borrowed, Placement.codeRegions]) _ touch hit))
  refine ⟨a.pc, a.live, image, ?_, Nat.min_le_right _ _, ?_, chunk_fits (Nat.le_of_lt more), ?_, scratch,
    ?_, room, ?_, ?_, ?_, a.link⟩
  · rw [a.count, width, BitVec.toNat_ofNat]
    have bounded : chunkSize s.place position ≤ 65536 := Nat.min_le_right _ _
    exact Nat.mod_eq_of_lt (by omega)
  · rw [a.source, regs.source, ← regs.processed, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [a.scratch, regs.scratch]
  · rw [a.output, regs.sp, cursor]
    rfl
  · rw [a.span, regs.sp]
  · rw [a.cursor, regs.sp]
  · rw [a.sp, regs.sp, Placement.localBase]; bv_omega

theorem EncoderArgs.restoredRegs {s : Invocation} {before ready finish : Cpu} {position : Nat}
    (a : EncoderArgs s.place.code before ready) (regs : LoopRegs s.place before position)
    (width : before.regs.rax = BitVec.ofNat 64 (chunkSize s.place position))
    (more : position < s.place.input.size)
    (abi : Snappy.CompressBlock.X86_64.PreservesCaller ready finish) :
    LoopRegs s.place finish (position + chunkSize s.place position) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abi.stack, a.sp, regs.sp, BitVec.sub_add_cancel]
  · have h : ready.regs.rbx = before.regs.rbx :=
      a.keep .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [abi.rbx, h]
    exact regs.source
  · have h : ready.regs.r12 = before.regs.r12 :=
      a.keep .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [abi.r12, h]
    exact regs.count
  · have h : ready.regs.r13 = before.regs.r13 :=
      a.keep .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [abi.r13, h]
    exact regs.scratch
  · have h : ready.regs.r14 = before.regs.r14 :=
      a.keep .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [abi.r14, h]
    exact regs.target
  · rw [abi.r15, a.advanced, width, BitVec.toNat_add, BitVec.toNat_ofNat, regs.processed]
    have total := chunk_fits (Nat.le_of_lt more)
    have lenBound : s.place.input.size < 2 ^ 64 := by
      have actual := before.regs.r12.isLt
      rwa [regs.count] at actual
    rw [Nat.mod_eq_of_lt (by omega : chunkSize s.place position < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

end Snappy.Compress.X86_64
