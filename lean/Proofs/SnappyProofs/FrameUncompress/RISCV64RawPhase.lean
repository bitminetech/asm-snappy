import SnappyProofs.FrameUncompress.RISCV64RawGate
import SnappyProofs.FrameUncompress.RISCV64RawPayload
import SnappyProofs.FrameUncompress.RISCV64DataReady
import SnappyProofs.FrameUncompress.RISCV64VerifyPayload

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Event Region separatedPoint)
open Snappy.UncompressBlock.RISCV64 (ByteView PreservedRegister)
open SnappyReference (Refusal)

def phaseQuota (p : Placement) (out : ByteArray) : Nat := p.length - out.size

def rawFailure (quota length : Nat) : Option Refusal :=
  if 65536 < length then some .chunkLength else if quota < length then some .tooLong else none

def rawPhaseTrace (p : Placement) (used : Nat) (out : ByteArray) (len : Nat) : List Event :=
  rawGateTrace p len ++
    if (rawFailure (phaseQuota p out) len).isSome then [] else rawPayloadTrace p (used + 8) (24 + out.size) len

structure DataPrelude (start : Invocation) (origin current : Cursor start) (used size : Nat) (out : ByteArray) (bodyPC : Nat) : Prop where
  regs : LoopRegs origin.cpu current.cpu
  layout : LoopReady start origin used out
  sp : current.cpu.reg 2 = start.place.stack
  bodyLength : (current.cpu.reg 24).toNat = size
  available : used + 4 + size ≤ start.place.bytes.size
  atBody : current.cpu.pc = start.place.code + BitVec.ofNat 64 bodyPC
  atSource : current.cpu.reg 7 = start.place.data + BitVec.ofNat 64 (used + 8)
  total : current.cpu.reg 30 = BitVec.ofNat 64 (size - 4)
  want : (current.cpu.reg 31).toNat = phaseQuota start.place out
  memory : current.memory = origin.memory.write64 (stackSlot start.place 14) (suppliedChecksum start.place (used + 4))
  kept : KeptOutsideFrame start current.cpu
  checksumSize : 4 ≤ size

set_option maxRecDepth 6000 in
theorem rawPhase {start : Invocation} (entry : Entry start)
    {origin before : Cursor start} {used size : Nat} {out : ByteArray}
    (ready : DataPrelude start origin before used size out 214) :
    ∃ after : Cursor start, Path start.place.code (rawPhaseTrace start.place used out (size - 4)) before.machine after.machine ∧
      (after.cpu.reg 24).toNat = size ∧
      match rawFailure (phaseQuota start.place out) (size - 4) with
      | none => AtChecksum start after used out (bodyBytes start.place (used + 8) (size - 4))
          (suppliedChecksum start.place (used + 4))
      | some why => Rejected start after why := by
  let len := size - 4
  let digest := suppliedChecksum start.place (used + 4)
  let need := phaseQuota start.place out
  change ∃ after : Cursor start, Path start.place.code (rawPhaseTrace start.place used out len) before.machine after.machine ∧
    (after.cpu.reg 24).toNat = size ∧
    match rawFailure need len with
    | none => AtChecksum start after used out (bodyBytes start.place (used + 8) len) digest
    | some why => Rejected start after why
  have fitsSource := ready.available
  have lengthMin := ready.checksumSize
  have input := entry.dataEnd
  have finite : len < 2^64 := by dsimp [len]; omega
  have lenExact : (before.cpu.reg 30).toNat = len := by
    rw [ready.total, BitVec.toNat_ofNat, Nat.mod_eq_of_lt finite]
  have saved : FrameSaved start before.memory := by
    rw [ready.memory]
    exact ready.layout.frame.writeLocal (slot := 14) (by decide) (by decide) digest
  have capacity : before.memory.read64 start.place.output = start.memory.read64 start.place.output := by
    rw [ready.memory, stackStoreCapacity entry origin.memory 14, ready.layout.capacity]
  obtain ⟨gated, gate, gatedPC, keeps, mem⟩ := rawGateReplay entry before ready.atBody lenExact ready.want
  have gRegs : LoopRegs before.cpu gated.cpu :=
    ⟨keeps 2 (by decide), keeps 9 (by decide), keeps 18 (by decide), keeps 19 (by decide),
      keeps 20 (by decide), keeps 21 (by decide), keeps 22 (by decide), keeps 23 (by decide)⟩
  have earlyKeeps : KeptOutsideFrame start gated.cpu := by
    apply ready.kept.update
    intro r kept _ _
    exact keeps r ((by decide +kernel : ∀ r, PreservedRegister r → r ≠ 5) r kept)
  have current : CanFinish start gated :=
    ⟨(keeps 2 (by decide)).trans ready.sp, mem.symm ▸ saved, earlyKeeps⟩
  have gLength : (gated.cpu.reg 24).toNat = size := by rw [keeps 24 (by decide), ready.bodyLength]
  by_cases large : 65536 < len
  · have pc : gated.cpu.pc = start.place.code + 462#64 := by simpa [large] using gatedPC
    refine ⟨gated, ?_, gLength, ?_⟩
    · simpa only [rawPhaseTrace, rawFailure, ite_eq_left large, Option.isSome_some, ite_true, List.append_nil] using gate
    · rw [rawFailure, ite_eq_left large]
      exact ⟨current, pc, by decide, mem.symm ▸ capacity⟩
  · by_cases quota : phaseQuota start.place out < len
    · have pc : gated.cpu.pc = start.place.code + 474#64 := by simpa [large, quota, need] using gatedPC
      refine ⟨gated, ?_, gLength, ?_⟩
      · simpa only [rawPhaseTrace, rawFailure, ite_eq_right large, ite_eq_left quota, Option.isSome_some,
          ite_true, List.append_nil] using gate
      · rw [rawFailure, ite_eq_right large, ite_eq_left quota]
        exact ⟨current, pc, by decide, mem.symm ▸ capacity⟩
    · have pc : gated.cpu.pc = start.place.code + 224#64 := by simpa [large, quota, need] using gatedPC
      have allRegs := ready.regs.trans gRegs
      have haveRoom := ready.layout.enough
      have oldSize := ready.layout.regs.outputBound
      have dataSize : out.size + len ≤ start.place.length := by dsimp [need, phaseQuota] at quota; omega
      have destRoom : 24 + out.size + len ≤ start.place.outputBytes.size := by
        change _ ≤ max 8 start.place.capacity
        omega
      have sourceRoom : used + 8 + len ≤ start.place.bytes.size := by dsimp [len]; omega
      have made : gated.cpu.reg 23 = BitVec.ofNat 64 out.size :=
        regNat _ _ ((congrArg BitVec.toNat allRegs.produced).trans ready.layout.regs.producedValue)
      obtain ⟨after, copied, payload⟩ := rawPayloadReplay entry gated (source := used + 8) (produced := out.size)
        (len := len) pc current.sp (allRegs.output.trans ready.layout.regs.output) made
        ((keeps 7 (by decide)).trans ready.atSource) ((keeps 30 (by decide)).trans ready.total) sourceRoom destRoom
      have rKeep : LoopRegs gated.cpu after.cpu := by
        have preserve (r : Reg) (h5 : r ≠ 5) (h6 : r ≠ 6) (h7 : r ≠ 7) (h30 : r ≠ 30) :=
          payload.registers r h5 h6 h7 h30
        exact ⟨preserve 2 (by decide) (by decide) (by decide) (by decide),
          preserve 9 (by decide) (by decide) (by decide) (by decide),
          preserve 18 (by decide) (by decide) (by decide) (by decide),
          preserve 19 (by decide) (by decide) (by decide) (by decide),
          preserve 20 (by decide) (by decide) (by decide) (by decide),
          preserve 21 (by decide) (by decide) (by decide) (by decide),
          preserve 22 (by decide) (by decide) (by decide) (by decide),
          preserve 23 (by decide) (by decide) (by decide) (by decide)⟩
      have loop : HeaderLoop start {after.cpu with pc := start.place.code + 62#64} used out.size :=
        ready.layout.regs.transport (allRegs.trans (rKeep.atPC _)) rfl
      have preserves : KeptOutsideFrame start after.cpu := by
        apply earlyKeeps.update
        intro r abi _ _
        have different :
            r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 30 :=
          (by decide +kernel : ∀ r, PreservedRegister r → r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 30) r abi
        exact payload.registers r different.1 different.2.1 different.2.2.1 different.2.2.2
      have separation := prefixSeparateFromWrites entry destRoom
      have preservePrefix : KeepsPrefix start.place gated.memory after.memory out.size := by
        have apart := (List.pairwise_cons.mp entry.mutableSeparate).1 start.place.outputBytes (by simp)
        have exclude (address : Addr) (owned : start.place.outputBytes.contains address 1) :
            ¬start.place.frame.contains address 1 := fun coll => separatedPoint apart coll owned
        constructor
        · intro address inside
          have point : start.place.outputBytes.contains address 1 := by
            change start.place.output.toNat ≤ address.toNat ∧ address.toNat + 1 ≤ start.place.output.toNat + max 8 start.place.capacity
            change start.place.output.toNat ≤ address.toNat ∧ address.toNat + 1 ≤ start.place.output.toNat + 8 at inside
            omega
          exact payload.cells address (fun hit => separatedPoint separation.2 inside hit) (exclude address point)
        · intro address inside
          have room := outputContained entry (offset := 24) (length := out.size) (by omega)
          have point := Snappy.GetUncompressedLength.RISCV64.containsSubregion room inside
          exact payload.cells address (fun hit => separatedPoint separation.1 inside hit) (exclude address point)
      have prior : ByteView gated.memory (start.place.output + 24#64) out := by
        rw [mem, ready.memory]
        exact stackStoreSlice entry origin.memory 14 _ _ out (outputContained entry (offset := 24) (by omega)) ready.layout.payload
      have view := prefixRead entry preservePrefix (by omega) prior
      have afterCapacity := (prefixCapacity entry preservePrefix).trans (mem.symm ▸ capacity)
      have digestWord : after.memory.read64 (stackSlot start.place 14) = digest := by
        rw [payload.checksum, mem, ready.memory, write64_read64_same]
      refine ⟨after, ?_, ?_, ?_⟩
      · simpa only [rawPhaseTrace, rawFailure, ite_eq_right large, ite_eq_right quota, Option.isSome_none, Bool.false_eq_true, ite_false]
          using gate.append copied
      · rw [payload.registers 24 (by decide) (by decide) (by decide) (by decide), gLength]
      · rw [rawFailure, ite_eq_right large, ite_eq_right quota]
        refine ⟨loop, payload.pc, payload.frame current.saved, preserves, afterCapacity, haveRoom, ?_, view,
          payload.bytes, payload.outputPointer, ?_, digestWord⟩
        · rwa [bodySize start.place sourceRoom]
        · rw [bodySize start.place sourceRoom]
          exact payload.outputLength

end Snappy.FrameUncompress.RISCV64
