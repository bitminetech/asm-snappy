import SnappyProofs.Uncompress.ARM64Machine
import SnappyProofs.GetUncompressedLength.ARM64Stack

namespace Snappy.Uncompress.ARM64

open Arm64
open SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (stackBase reserve_frame reservedState frameState prelude
  saveSites stackStores storeStack savePair SaveSite StackWritable store_pair prelude_stack_stores)

def StackCodeSeparate (base frame : Addr) : Prop :=
  ∀ (site : Fin Image.arm64Words.length) lane, lane < 4 → ∀ offset < 128,
    base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠ frame + BitVec.ofNat 64 offset

theorem loaded_of_cells {base : Addr} {memory next : Memory}
    (image : Loaded base memory)
    (permission : ∀ address, next.perm address = memory.perm address)
    (equal : ∀ (site : Fin Image.arm64Words.length) lane, lane < 4 →
      next.cells (base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane) =
        memory.cells (base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane)) :
    Loaded base next := by
  intro site
  obtain ⟨aligned, executable, word⟩ := image site
  refine ⟨aligned, ?_, ?_⟩
  · simpa only [Memory.canExec, allPerm_eq permission] using executable
  · have zero : next.cells (base + BitVec.ofNat 64 (4 * site.val)) =
        memory.cells (base + BitVec.ofNat 64 (4 * site.val)) := by
      simpa using equal site 0 (by decide)
    have one := equal site 1 (by decide)
    have two := equal site 2 (by decide)
    have three := equal site 3 (by decide)
    simpa [Memory.read32, Memory.read8, zero, one, two, three] using word

set_option maxHeartbeats 2000000 in
theorem loaded_after_write {base frame : Addr} {memory : Memory} (image : Loaded base memory)
    (separate : StackCodeSeparate base frame) (offset : Nat) (fits : offset + 8 ≤ 128)
    (word : Addr) : Loaded base (memory.write64 (frame + BitVec.ofNat 64 offset) word) := by
  let dest := frame + BitVec.ofNat 64 offset
  refine loaded_of_cells (next := memory.write64 dest word) image (fun addr => write64_perm memory dest addr word) ?_
  intro site lane laneFit
  refine write64_cells_outside memory dest (base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane) word ?_
  intro i hi
  simpa only [dest, BitVec.add_assoc, ← BitVec.ofNat_add] using separate site lane laneFit (offset + i) (by omega)

theorem loaded_after_pair {base frame : Addr} {s : State} (image : Loaded base s.mem)
    (separate : StackCodeSeparate base frame) (offset : Nat) (fits : offset + 16 ≤ 128)
    (first second : Reg) :
    Loaded base (savePair first second (frame + BitVec.ofNat 64 offset) s) := by
  unfold savePair
  have next : (frame + BitVec.ofNat 64 offset) + 8 = frame + BitVec.ofNat 64 (offset + 8) :=
    (BitVec.add_assoc frame (BitVec.ofNat 64 offset) 8).trans
      (congrArg (frame + ·) (BitVec.ofNat_add offset 8).symm)
  rw [next]
  exact loaded_after_write (loaded_after_write image separate offset (by omega) _) separate
    (offset + 8) (by omega) _

theorem reserve_effect (base : Addr) (s : State) (aligned : s.spAligned = true)
    (writable : StackWritable s.mem (stackBase s)) :
    (program base).evalInst (.stp .W64 .x29 .lr (.PreIndex .sp (-128))) s = reservedState s := by
  have first := writable 0 (by decide)
  have second := writable 8 (by decide)
  simp only [stackBase, BitVec.sub_eq_add_neg] at first second
  simp only [BitVec.add_zero] at first
  change s.mem.canWrite (s.sp + 0xffffffffffffff80#64) 8 = true at first
  change s.mem.canWrite (s.sp + 0xffffffffffffff80#64 + 8#64) 8 = true at second
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, Memory.writeSized, MemWidth.bytes, reservedState,
    stackBase, savePair, BitVec.sub_eq_add_neg, aligned, first, second]

theorem frame_pointer (base : Addr) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD .x29 .sp 0 false) s =
      (s.writeReg64 .x29 s.sp).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg, State.readReg64, Snappy.FrameCompressSize.ARM64.model_add_result]

end Snappy.Uncompress.ARM64
