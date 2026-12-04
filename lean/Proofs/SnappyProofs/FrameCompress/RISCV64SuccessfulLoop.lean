import SnappyProofs.FrameCompress.RISCV64PacketLoop

noncomputable section

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event site)
open Snappy.FrameCompress (EncodedChunks)

inductive LoopSchedule (s : Invocation) : Nat → Nat → List Event → List UInt8 → Prop where
  | done (position cursor : Nat) : position = s.place.bytes.length →
      LoopSchedule s position cursor [site s.place.code 128 4] []
  | step {position cursor width : Nat} {data packet remaining : List UInt8} {head tail : List Event}
      {before after : Cursor s} :
      PacketRound s before after position cursor width data packet head →
      LoopSchedule s (position + width) (cursor + packet.length) tail remaining →
      LoopSchedule s position cursor (head ++ tail) (packet ++ remaining)

structure LoopFinished (s : Invocation) (before after : Cursor s) (position cursor : Nat)
    (framed : List UInt8) (count : Nat) (trace : List Event) : Prop where
  pc : after.cpu.pc = s.place.code + 418#64
  registers : LoopRegisters s.place after.cpu s.place.bytes.length (cursor + framed.length)
  encoded : EncodedChunks (s.place.bytes.drop position) framed count
  capacity : cursor + framed.length ≤ s.place.outputCapacity
  steps : trace.length ≤ 1 + count * roundBudget
  fixed : FixedRegs before.cpu after.cpu
  schedule : LoopSchedule s position cursor trace framed
  saved : FrameSaved s before.memory → FrameSaved s after.memory
  output : ∀ addr, s.place.output.contains addr 1 → after.memory.cells addr =
    (copyMem before.memory (s.place.output.base + BitVec.ofNat 64 cursor) framed).cells addr

theorem run_packets {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place)
    (cur : Cursor s) {position cursor : Nat} (pc : cur.cpu.pc = s.place.code + 128#64)
    (layout : LoopRegisters s.place cur.cpu position cursor)
    (fits : position ≤ s.place.bytes.length) (minimum : 24 ≤ cursor)
    (room : cursor + remainingCost (s.place.bytes.length - position) ≤ s.place.outputCapacity) :
    ∃ after : Cursor s, ∃ trace framed count,
      Path s.place.code trace cur.machine after.machine ∧ LoopFinished s cur after position cursor framed count trace := by
  let remaining := s.place.bytes.length - position
  have runs (n : Nat) (cur : Cursor s) (position cursor : Nat) (pc : cur.cpu.pc = s.place.code + 128#64)
      (layout : LoopRegisters s.place cur.cpu position cursor) (fits : position ≤ s.place.bytes.length)
      (width : n = s.place.bytes.length - position) (minimum : 24 ≤ cursor)
      (room : cursor + remainingCost n ≤ s.place.outputCapacity) :
      ∃ after : Cursor s, ∃ trace framed count,
        Path s.place.code trace cur.machine after.machine ∧ LoopFinished s cur after position cursor framed count trace := by
    induction n using Nat.strongRecOn generalizing cur position cursor with
    | ind n ih =>
      by_cases atEnd : s.place.bytes.length ≤ position
      · have last : position = s.place.bytes.length := by omega
        obtain ⟨done, finalTest, reached, stable, unchanged⟩ := loop_test entry cur pc layout fits
        have regs (r : Reg) : done.cpu.reg r = cur.cpu.reg r := by simp only [CPU.reg, stable]
        have parked : LoopRegisters s.place done.cpu s.place.bytes.length (cursor + ([] : List UInt8).length) := by
          refine ⟨⟨(regs 2).trans layout.general.stack, (regs 9).trans layout.general.payload,
            (regs 18).trans layout.general.count, (regs 19).trans layout.general.scratch,
            (regs 20).trans layout.general.output⟩, ?_, (regs 22).trans layout.cursor,
            (regs 24).trans layout.compressed⟩
          rw [regs, layout.position, last]
        refine ⟨done, [site s.place.code 128 4], [], 0, Path.step finalTest (.done _),
          ⟨by simpa only [ite_eq_left atEnd] using reached, parked, ?_, by simp; omega, by change 1 ≤ 1; decide, fun r _ => regs r, .done position cursor last, ?_, ?_⟩⟩
        · have empty : s.place.bytes.drop position = [] := List.drop_eq_nil_of_le atEnd
          exact empty.symm ▸ EncodedChunks.empty
        · rw [unchanged]
          exact id
        · intro addr _
          rw [unchanged]
          rfl
      · have more := Nat.lt_of_not_ge atEnd
        have startRoom : cursor + remainingCost (s.place.bytes.length - position) ≤ s.place.outputCapacity := width ▸ room
        obtain ⟨one, ran, data, packet, segment, step⟩ := frame_round entry cur pc layout more space minimum startRoom
        let size := nextWidth s.place position
        have positive : 0 < size := step.nonempty
        have extent : position + size ≤ s.place.bytes.length := step.fits
        have packetBound := step.size
        change packet.length ≤ 8 + size at packetBound
        have rest : s.place.bytes.length - (position + size) < n := by omega
        have recurrence := remainingCost_step n (by omega)
        have tile : min n 65536 = size := by rw [width]; rfl
        have leftVolume : n - size = s.place.bytes.length - (position + size) := by omega
        rw [tile, leftVolume] at recurrence
        have remainingRoom : cursor + packet.length + remainingCost (s.place.bytes.length - (position + size)) ≤
            s.place.outputCapacity := by omega
        obtain ⟨after, tail, later, count, continued, finish⟩ :=
          ih _ rest one (position + size) (cursor + packet.length) step.pc step.registers extent rfl (by omega) remainingRoom
        have split : s.place.bytes.drop position = data ++ s.place.bytes.drop (position + size) := by
          rw [step.input, rawPayload, ← List.drop_drop]
          exact (List.take_append_drop size (s.place.bytes.drop position)).symm
        have dataLen : data.length = size := step.input ▸ rawPayload_length extent
        have tiled : data.length = min (s.place.bytes.drop position).length EthLib.Networking.Snappy.maxChunkLength := by
          rw [dataLen, List.length_drop]
          rfl
        obtain ⟨block, valid, equal⟩ := step.encoding
        have appendRef : EncodedChunks (s.place.bytes.drop position) (packet ++ later) (count + 1) := by
          rw [equal]
          exact .chunk split (by omega) tiled valid finish.encoded
        refine ⟨after, ran ++ tail, packet ++ later, count + 1, segment.append continued, ⟨finish.pc, ?_, appendRef, ?_, ?_, step.fixed.trans finish.fixed, .step step finish.schedule,
          fun saved => finish.saved (step.saved saved), ?_⟩⟩
        · simpa only [List.length_append, Nat.add_assoc] using finish.registers
        · simpa only [List.length_append, Nat.add_assoc] using finish.capacity
        · rw [List.length_append, Nat.add_mul]
          have headCost := step.steps
          have tailCost := finish.steps
          omega
        · intro addr owned
          rw [finish.output addr owned, copyMem_append]
          have next : s.place.output.base + BitVec.ofNat 64 cursor + BitVec.ofNat 64 packet.length =
              s.place.output.base + BitVec.ofNat 64 (cursor + packet.length) := by
            rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
          rw [next]
          exact copyMem_cells _ addr later (step.output addr owned)
  exact runs remaining cur position cursor pc layout fits rfl minimum room

end Snappy.FrameCompress.RISCV64
