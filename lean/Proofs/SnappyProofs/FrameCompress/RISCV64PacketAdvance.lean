import SnappyProofs.FrameCompress.RISCV64CopyLoop
import SnappyProofs.FrameCompress.RISCV64FixedRegs
import SnappyProofs.FrameCompress.RISCV64JumpControl
import SnappyProofs.FrameCompress.RISCV64ChunkGate

noncomputable section

set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event site)

def packetAdvanceTrace (p : Placement) (kind : CopyKind) : List Event :=
  (match kind with | .compressed => [site p.code 316 2] | .uncompressed => []) ++
    [site p.code 414 2, site p.code 416 2]

private theorem copyJoin {s : Invocation} {image : Encoder.Image} (entry : Entry image s)
    (kind : CopyKind) (cur : Cursor s) (pc : cur.cpu.pc = s.place.code + BitVec.ofNat 64 (kind.top + 20)) :
    ∃ join : Cursor s, Path s.place.code
      (match kind with | .compressed => [site s.place.code 316 2] | .uncompressed => [])
      cur.machine join.machine ∧ join.cpu.pc = s.place.code + 414#64 ∧
      (∀ r, join.cpu.reg r = cur.cpu.reg r) ∧ join.memory = cur.memory := by
  cases kind
  · obtain ⟨join, path, view, memory⟩ := jumpRow entry cur (offset := 316) (target := 414) 49 98
      rfl rfl pc ⟨rfl, rfl⟩ rfl (by decide +kernel) (by decide)
    exact ⟨join, .step path (.done _), by rw [view], fun r => by rw [view]; rfl, memory⟩
  · exact ⟨cur, .done _, pc, fun _ => rfl, rfl⟩

private theorem advancePosition : Linear 414 [.cAdd 21 23] :=
  .step (reviewed 414) rfl rfl rfl rfl (.stop _)

theorem advance_packet {s : Invocation} {image : Encoder.Image} (entry : Entry image s)
    (kind : CopyKind) (cur : Cursor s) {position cursor width : Nat}
    (pc : cur.cpu.pc = s.place.code + BitVec.ofNat 64 (kind.top + 20))
    (layout : LoopRegisters s.place cur.cpu position cursor)
    (count : cur.cpu.reg 23 = BitVec.ofNat 64 width) :
    ∃ after : Cursor s,
      Path s.place.code (packetAdvanceTrace s.place kind) cur.machine after.machine ∧
      after.cpu.pc = s.place.code + 128#64 ∧ LoopRegisters s.place after.cpu (position + width) cursor ∧
      FixedRegs cur.cpu after.cpu ∧ after.memory = cur.memory := by
  obtain ⟨join, joinPath, at414, preserved, joinedMem⟩ := copyJoin entry kind cur pc
  obtain ⟨added, addPath, addCPU, addMem⟩ := advancePosition.replay entry join at414
  have at416 : added.cpu.pc = s.place.code + 416#64 := by
    rw [addCPU]
    change join.cpu.pc + 2#64 = _
    rw [at414, BitVec.add_assoc]
    rfl
  obtain ⟨after, repeatPath, repeated, repeatMem⟩ := jumpRow entry added (offset := 416) (target := 128)
    (-144) (-288) rfl rfl at416 ⟨rfl, rfl⟩ rfl (by decide +kernel) (by decide)
  have gpr (r : Reg) (other : r ≠ 21#5) : after.cpu.reg r = cur.cpu.reg r := by
    rw [repeated, addCPU]
    simpa [sequence, Operation.apply, Operation.width, Operation.destination, CPU.advance, CPU.reg, CPU.put,
      other] using preserved r
  refine ⟨after, ?_, by rw [repeated], ?_, fun r stay => gpr r (stay.ne (by decide)),
    repeatMem.trans (addMem.trans joinedMem)⟩
  · cases kind <;> exact joinPath.append (addPath.append (.step repeatPath (.done _)))
  refine ⟨⟨(gpr 2 (by decide)).trans layout.general.stack, (gpr 9 (by decide)).trans layout.general.payload,
    (gpr 18 (by decide)).trans layout.general.count, (gpr 19 (by decide)).trans layout.general.scratch,
    (gpr 20 (by decide)).trans layout.general.output⟩, ?_,
    (gpr 22 (by decide)).trans layout.cursor, (gpr 24 (by decide)).trans layout.compressed⟩
  rw [repeated, addCPU]
  change join.cpu.reg 21 + join.cpu.reg 23 = _
  rw [preserved, preserved, layout.position, count, BitVec.ofNat_add_ofNat]

end Snappy.FrameCompress.RISCV64
