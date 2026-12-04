import SnappyProofs.FrameUncompress.RISCV64CrcEntry
import SnappyProofs.FrameUncompress.RISCV64Saved
import SnappyProofs.Crc32c.RISCV64Complete

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.Crc32c.RISCV64 (CallCode CallInput CallResult complete_linked maskedOutput schedule Preserved)

structure CrcReturned (start : Invocation) (before after : Cursor start) (bytes : ByteArray) : Prop where
  path : Path start.place.code ((schedule before.memory before.cpu bytes).map checksumObserved) before.machine after.machine
  pc : after.cpu.pc = start.place.code + 330#64
  status : after.cpu.reg 10 = 0
  registers : Preserved before.cpu after.cpu
  memory : after.memory = before.memory.write64 (stackSlot start.place 10) (maskedOutput bytes)
  result : after.memory.read64 (stackSlot start.place 10) = maskedOutput bytes
  frame : FrameSaved start before.memory → FrameSaved start after.memory

theorem crcReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    {offset : Nat} {bytes : ByteArray} (ready : CrcReady start before offset bytes)
    (code : CallCode before.machine before.memory (crcBase start.place.code)) :
    ∃ after : Cursor start, CrcReturned start before after bytes := by
  have input := crcCallInput entry before ready code
  obtain ⟨machine, cpu, run⟩ := Snappy.Crc32c.RISCV64.call input
  let dest := stackSlot start.place 10
  let word := maskedOutput bytes
  have writes := input.data.output before.machine (fun _ _ => rfl)
  have inRange : (dest.toNat + 8 ≤ 2^64) := by
    have range := writes.physical.inRange
    rwa [ready.output] at range
  obtain ⟨_, room, _⟩ := stackRowAddress entry before.cpu ready.sp 10
  have frameMember : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
  have memory : RAMAgrees (before.memory.write64 dest word) machine := by
    rw [← writeByteList_store_eight]
    have ram := storeBytes_agrees before.memory before.machine dest 8 word before.ram inRange
    intro a mapped
    have same := run.mem
    rw [ready.output] at same
    rw [same]
    exact ram a mapped
  have raw (a : Nat) (outside : a < dest.toNat ∨ dest.toNat + 8 ≤ a) :
      machine.mem.get? a = before.machine.mem.get? a := by
    rw [run.mem, ready.output]
    apply putByteList_lookup_outside
    intro pair item
    rw [storeBytes, List.mem_ofFn] at item
    obtain ⟨i, rfl⟩ := item
    have bound := i.isLt
    change a ≠ dest.toNat + i.val
    omega
  let after := before.storeWord entry frameMember room run.regs memory run.sys raw
  have linked := run.runs
  rw [ready.pc] at linked
  have native := linkChecksum linked (complete_linked linked).known
  have observed := run.trace
  rw [ready.pc] at observed
  rw [observed] at native
  exact ⟨after, native, run.pc.trans ready.ra, run.status, run.kept, rfl, write64_read64_same _ _ _,
    fun saved => saved.writeLocal (slot := 10) (by decide) (by decide) word⟩

end Snappy.FrameUncompress.RISCV64
