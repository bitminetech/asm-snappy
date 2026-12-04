import SnappyProofs.FrameUncompress.RISCV64Published

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)
open SnappyReference (Refusal)
open Snappy.UncompressBlock.RISCV64 (PreservedRegister)

def refusalOffset : Refusal → Nat
  | .bufferTooSmall => 450
  | .corrupt => 446
  | .tooLarge => 450
  | .streamIdentifier => 454
  | .unskippableChunk => 458
  | .chunkLength => 462
  | .checksum => 466
  | .truncated => 470
  | .tooLong => 474

theorem refusalRow (why : Refusal) (admitted : why ≠ .tooLarge) :
    StatusRow (refusalOffset why) (BitVec.ofNat 6 why.status) := by
  cases why
  · exact status1
  · exact status2
  · contradiction
  · exact status4
  · exact status5
  · exact status6
  · exact status7
  · exact status8
  · exact status9

structure CanFinish (start : Invocation) (before : Cursor start) : Prop where
  sp : before.cpu.reg 2 = start.place.stack
  saved : FrameSaved start before.memory
  kept : KeptOutsideFrame start before.cpu

structure Rejected (start : Invocation) (before : Cursor start) (why : Refusal) : Prop where
  ready : CanFinish start before
  pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 (refusalOffset why)
  supported : why ≠ .tooLarge
  capacity : before.memory.read64 start.place.output = start.memory.read64 start.place.output

structure Finished (start : Invocation) (after : Cursor start) (ret : Addr) : Prop where
  pc : after.cpu.pc = start.view.reg 1
  abi : ∀ r, PreservedRegister r → after.cpu.reg r = start.view.reg r
  status : after.cpu.reg 10 = ret
  capacity : after.memory.read64 start.place.output = start.memory.read64 start.place.output

def doneTrace (p : Placement) (offset : Nat) : List Event :=
  statusTrace p offset ++ returnTrace p

theorem finishStatus {start : Invocation} (entry : Entry start) (before : Cursor start)
    (ready : CanFinish start before) {offset : Nat} {value : BitVec 6} (row : StatusRow offset value)
    (atRow : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (capacity : before.memory.read64 start.place.output = start.memory.read64 start.place.output) :
    ∃ after : Cursor start, Path start.place.code (doneTrace start.place offset) before.machine after.machine ∧
      Finished start after (value.signExtend 64) ∧ after.memory = before.memory := by
  obtain ⟨status, trace, pc, regs, same⟩ := statusReplay entry before row atRow
  have sp : status.cpu.reg 2 = start.place.stack := by
    rw [regs 2]
    exact ready.sp
  have keepStatus : KeptOutsideFrame start status.cpu := by
    apply ready.kept.update
    intro r abi _ _
    have h : r ≠ 10 := by
      intro eq
      subst r
      revert abi
      decide
    rw [regs r, reg_put, ite_eq_right h]
    split
    · rename_i zero
      subst r
      exact (reg_zero before.cpu).symm
    · rfl
  obtain ⟨after, tail, result⟩ := exitReplay entry status pc sp (same.symm ▸ ready.saved) keepStatus
  have memory := result.memory.trans same
  refine ⟨after, trace.append tail, ⟨result.pc, result.abi, ?_, memory.symm ▸ capacity⟩, memory⟩
  rw [result.status, regs 10]
  rfl

theorem finishRefusal {start : Invocation} (entry : Entry start) (before : Cursor start)
    {why : Refusal} (rejected : Rejected start before why) :
    ∃ after : Cursor start, Path start.place.code (doneTrace start.place (refusalOffset why))
      before.machine after.machine ∧ Finished start after (BitVec.ofNat 64 why.status) := by
  obtain ⟨after, trace, finished, _⟩ := finishStatus entry before rejected.ready (refusalRow why rejected.supported)
    rejected.pc rejected.capacity
  have status : (BitVec.ofNat 6 why.status).signExtend 64 = BitVec.ofNat 64 why.status := by
    cases why <;> rfl
  exact ⟨after, trace, status ▸ finished⟩

def publishAndReturnTrace (p : Placement) (used : Nat) : List Event :=
  gateTrace p used p.length ++ publishTrace p ++ doneTrace p 442

theorem finishSuccess {start : Invocation} (entry : Entry start) (before : Cursor start)
    {used : Nat} {data : ByteArray} (ready : LoopReady start before used data) (full : data.size = start.place.length) :
    ∃ after : Cursor start, Path start.place.code (publishAndReturnTrace start.place used) before.machine after.machine ∧
      Finished start after 0#64 ∧ Published start after.memory used data := by
  obtain ⟨atPublish, gate, g, same⟩ := gateReplay entry before ready.regs
  have pc : atPublish.cpu.pc = start.place.code + 428#64 := by simpa [gateTarget, full] using g.atTarget
  have sp := (g.preserved 2 (by decide) (by decide) (by decide)).trans ready.regs.stack
  have output := (g.preserved 20 (by decide) (by decide) (by decide)).trans ready.regs.output
  have consumed := (g.preserved 21 (by decide) (by decide) (by decide)).trans ready.regs.consumed
  have enough := ready.enough
  obtain ⟨published, trace, finishPC, regs, memory⟩ :=
    publishReplay entry atPublish pc output consumed (by omega)
  have usedWord := (g.preserved 22 (by decide) (by decide) (by decide)).trans ready.regs.usedWord
  have wanted := (g.preserved 19 (by decide) (by decide) (by decide)).trans (regNat _ _ ready.regs.wanted)
  have words := finalPublish entry before.memory used data full enough ready.capacity ready.payload
  have effect : published.memory =
      publishMemory start.place before.memory (BitVec.ofNat 64 used) (BitVec.ofNat 64 start.place.length) := by
    rw [memory, same, usedWord, wanted]
  have saved : FrameSaved start published.memory := by
    rw [effect]
    exact publishFrame entry before.memory (by omega) ready.frame
  have kept : KeptOutsideFrame start published.cpu := by
    apply ready.kept.update
    intro r eligible _ _
    have neq : r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 :=
      (by decide +kernel : ∀ r, PreservedRegister r → r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7) r eligible
    exact (regs r neq.1).trans (g.preserved r neq.1 neq.2.1 neq.2.2)
  have layout : CanFinish start published := ⟨(regs 2 (by decide)).trans sp, saved, kept⟩
  have observed : Published start published.memory used data := effect.symm ▸ words
  obtain ⟨after, endPath, finished, unchanged⟩ := finishStatus entry published layout status0 finishPC observed.capacity
  have route := gate.append (trace.append endPath)
  refine ⟨after, ?_, finished, unchanged.symm ▸ observed⟩
  simpa only [publishAndReturnTrace, full, List.append_assoc] using route

end Snappy.FrameUncompress.RISCV64
