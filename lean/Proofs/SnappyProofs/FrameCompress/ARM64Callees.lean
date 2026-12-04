import SnappyProofs.FrameCompress.ARM64Loader
import SnappyProofs.Crc32c.ARM64Call
import SnappyProofs.CompressBlock.ARM64Call

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)

theorem crc_table_base (base : Addr) :
    crcBase base + BitVec.ofNat 64 Snappy.Crc32c.ARM64.tableOffset = base + 1056#64 := by
  unfold crcBase
  change base - 1648#64 + 2704#64 = base + 1056#64
  bv_omega

private theorem crc_step {base checksum : Addr} {s t : State}
    (step : Step (Snappy.Crc32c.ARM64.program checksum) s t) : Step (program base) s t := by
  cases step with
  | exec running loaded => exact .exec running loaded
  | halt_unmapped running unmapped nohook => exact .halt_unmapped running unmapped nohook
  | extern _ hook _ _ => cases hook
  | extern_fault _ hook _ => cases hook

theorem crc_steps {base checksum : Addr} {input finish : State}
    {trace : List Snappy.Crc32c.ARM64.Event} (path : Snappy.Crc32c.ARM64.Run checksum trace input finish) :
    Steps (program base) input finish := by
  induction path with
  | last _ step => exact .step (crc_step step) (.refl _)
  | next _ step _ ih => exact .step (crc_step step) ih

def noSystem : Option Instr → Bool
  | some (.system _ _) => false
  | _ => true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem encoder_no_system :
    ∀ i : Fin Snappy.CompressBlock.Image.arm64Words.length,
      noSystem (decode Snappy.CompressBlock.Image.arm64Words[i]) = true := by
  decide +kernel

theorem eval_encoder {base callee : Addr} {input : State} {op : Instr}
    (outside : noSystem (some op) = true) :
    (program base).evalInst op input =
      (Snappy.CompressBlock.ARM64.program callee).evalInst op input := by
  cases op <;> first | rfl | contradiction

private theorem encoder_step {base callee : Addr} {s t : State} {op : Instr}
    (retired : Snappy.CompressBlock.ARM64.Retirement callee op s t) :
    Step (program base) s t := by
  have checked := encoder_no_system retired.index
  rw [retired.opcode] at checked
  obtain ⟨aligned, executable, bytes⟩ := retired.image retired.index
  have fetched : (program base).fetchMem s.mem s.pc = some op := by
    rw [retired.pc]
    change (if (callee + BitVec.ofNat 64 (4 * retired.index.val)).toNat % 4 ≠ 0 then none
      else if !(s.mem.canExec (callee + BitVec.ofNat 64 (4 * retired.index.val)) 4) then none
      else decode (s.mem.read32 (callee + BitVec.ofNat 64 (4 * retired.index.val)))) = some op
    rw [ite_eq_right (not_not_intro aligned)]
    simpa only [executable, Bool.not_true, Bool.false_eq_true, ite_false, bytes] using retired.opcode
  exact ((eval_encoder (base := base) (callee := callee) checked).trans retired.evaluated) ▸
    Step.exec retired.running fetched

private theorem encoder_invocation {base callee : Addr} {input finish : State} {count : Nat}
    {trace : List Snappy.CompressBlock.ARM64.Access}
    (run : Snappy.CompressBlock.ARM64.Invocation callee input finish count trace) :
    Steps (program base) input finish := by
  induction run with
  | returned last => exact .step (encoder_step last) (.refl _)
  | executed first _ _ rest => exact .step (encoder_step first) rest

theorem encoder_steps {base callee : Addr} {input finish : State} {bytes : ByteArray}
    {count : Nat} {trace : List Snappy.CompressBlock.ARM64.Access}
    (called : Snappy.CompressBlock.ARM64.CallResult callee input finish bytes count trace) :
    Steps (program base) input finish :=
  encoder_invocation called.runs

end Snappy.FrameCompress.ARM64
