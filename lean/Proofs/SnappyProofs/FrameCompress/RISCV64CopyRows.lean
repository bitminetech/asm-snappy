import SnappyProofs.FrameCompress.RISCV64ByteLoad
import SnappyProofs.FrameCompress.RISCV64JumpControl

noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event site)

inductive CopyKind where
  | compressed
  | uncompressed

def CopyKind.top : CopyKind → Nat
  | .compressed => 296
  | .uncompressed => 394

def copyAdvanceOps : List Operation := [.cAddImm 30 1, .cAddImm 22 1, .cAddImm 7 (-1)]

private theorem copyAdvance_linked (kind : CopyKind) : Linear (kind.top + 12) copyAdvanceOps := by
  cases kind
  · exact .step (reviewed 308) rfl rfl rfl rfl (.step (reviewed 310) rfl rfl rfl rfl (.step (reviewed 312) rfl rfl rfl rfl (.stop _)))
  · exact .step (reviewed 406) rfl rfl rfl rfl (.step (reviewed 408) rfl rfl rfl rfl (.step (reviewed 410) rfl rfl rfl rfl (.stop _)))

theorem copyGuard {start : Invocation} {image : Encoder.Image} (entry : Entry image start)
    (cur : Cursor start) (kind : CopyKind) (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 kind.top) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code kind.top 4) cur.machine after.machine ∧
      after.cpu = {cur.cpu with pc := (start.place.code + BitVec.ofNat 64
        (if cur.cpu.reg 7 = 0 then kind.top + 20 else kind.top + 4))} ∧ after.memory = cur.memory := by
  cases kind with
  | compressed =>
    simpa [CopyKind.top, branchTaken, show cur.cpu.reg 0#5 = 0#64 from rfl] using branch_row entry cur (offset := 296) (target := 316)
      7 0 20 .BEQ rfl rfl pc ⟨rfl,rfl⟩ (by decide +kernel) (by decide)
  | uncompressed =>
    simpa [CopyKind.top, branchTaken, show cur.cpu.reg 0#5 = 0#64 from rfl] using branch_row entry cur (offset := 394) (target := 414)
      7 0 20 .BEQ rfl rfl pc ⟨rfl,rfl⟩ (by decide +kernel) (by decide)

theorem copyRead {start : Invocation} {image : Encoder.Image} (entry : Entry image start)
    (cur : Cursor start) (kind : CopyKind) (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 (kind.top + 4))
    (readable : Readable start.place (cur.cpu.reg 30) 1) :
    ∃ after : Cursor start,
      Retires start.place.code (site start.place.code (kind.top + 4) 4 [⟨.read,cur.cpu.reg 30,1⟩])
      cur.machine after.machine ∧ after.cpu = (cur.cpu.put 6 ((cur.memory.read8 (cur.cpu.reg 30)).zeroExtend 64)).advance 4 ∧
      after.memory = cur.memory := by
  have address : cur.cpu.reg 30 + (0#12).signExtend 64 = cur.cpu.reg 30 := BitVec.add_zero _
  cases kind
  · exact byteLoad entry cur (site := reviewed 300) 30 6 0 rfl rfl pc ⟨rfl,rfl⟩ address readable
  · exact byteLoad entry cur (site := reviewed 398) 30 6 0 rfl rfl pc ⟨rfl,rfl⟩ address readable

theorem copyWrite {start : Invocation} {image : Encoder.Image} (entry : Entry image start)
    (cur : Cursor start) (kind : CopyKind) (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 (kind.top + 8))
    (writable : Writable start.place (cur.cpu.reg 22) 1) :
    ∃ after : Cursor start,
      Retires start.place.code (site start.place.code (kind.top + 8) 4 [⟨.write,cur.cpu.reg 22,1⟩])
      cur.machine after.machine ∧ after.cpu = cur.cpu.advance 4 ∧
      after.memory = cur.memory.write8 (cur.cpu.reg 22) ((cur.cpu.reg 6).setWidth 8) := by
  have address : cur.cpu.reg 22 + (0#12).signExtend 64 = cur.cpu.reg 22 := BitVec.add_zero _
  have bytes : ∀ i < StoreWidth.byte.bytes, Writable start.place (cur.cpu.reg 22 + BitVec.ofNat 64 i) 1 := by
    intro i h
    have zero : i = 0 := by change i < 1 at h; omega
    subst i
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact writable
  cases kind with
  | compressed =>
    obtain ⟨after, step, view, mem⟩ := storeRow entry cur (site := reviewed 304) .byte 22 6 0
      rfl rfl pc ⟨rfl,rfl⟩ address writable (.inl rfl) bytes
    exact ⟨after, step, view, mem.trans (writeByteList_store_one _ _ _)⟩
  | uncompressed =>
    obtain ⟨after, step, view, mem⟩ := storeRow entry cur (site := reviewed 402) .byte 22 6 0
      rfl rfl pc ⟨rfl,rfl⟩ address writable (.inl rfl) bytes
    exact ⟨after, step, view, mem.trans (writeByteList_store_one _ _ _)⟩

theorem copyAdvance {start : Invocation} {image : Encoder.Image} (entry : Entry image start)
    (cur : Cursor start) (kind : CopyKind) (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 (kind.top + 12)) :
    ∃ after : Cursor start, Path start.place.code (linearTrace start.place.code (kind.top + 12) copyAdvanceOps)
      cur.machine after.machine ∧ after.cpu = sequence cur.cpu copyAdvanceOps ∧ after.memory = cur.memory :=
  (copyAdvance_linked kind).replay entry cur pc

theorem copyRepeat {start : Invocation} {image : Encoder.Image} (entry : Entry image start)
    (cur : Cursor start) (kind : CopyKind) (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 (kind.top + 18)) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code (kind.top + 18) 2)
      cur.machine after.machine ∧ after.cpu = {cur.cpu with pc := start.place.code + BitVec.ofNat 64 kind.top} ∧
      after.memory = cur.memory := by
  cases kind
  · exact jumpRow entry cur (offset := 314) (target := 296) (-9) (-18) rfl rfl pc ⟨rfl,rfl⟩ rfl
      (by decide +kernel) (by decide)
  · exact jumpRow entry cur (offset := 412) (target := 394) (-9) (-18) rfl rfl pc ⟨rfl,rfl⟩ rfl
      (by decide +kernel) (by decide)

end Snappy.FrameCompress.RISCV64
