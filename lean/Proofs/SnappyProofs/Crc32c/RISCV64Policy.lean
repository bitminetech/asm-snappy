import SnappyProofs.Crc32c.RISCV64Loads
import SnappyModels.Crc32cTable

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open SnappyProofs.RISCV64Scalar

def payloadStart (memory : Memory) (initial : CPU) : Addr := memory.read64 (initial.reg 10)

def payloadCount (memory : Memory) (initial : CPU) : Addr := memory.read64 (initial.reg 10 + 8#64)

def tableStart (initial : CPU) : Addr := initial.pc + BitVec.ofNat 64 tableOffset

def tableAddress (initial : CPU) (index : Fin 256) : Addr :=
  tableStart initial + BitVec.ofNat 64 (4 * index.val)

structure StoreGrant (m : RegisterMachine) (address : Addr) (n : Nat) : Prop where
  ordinary : ScalarDataRAM m address n
  physical : PhysicalRAM m address n (.Store .Data)
  mmio : (within_mmio_writable (.Physaddr address) n).run m = .ok false m

/-- Every data access uses the caller's physical RAM grants. The proof may
reuse them once the modeled system register values have been preserved. -/
structure DataPolicy (entry : RegisterMachine) (memory : Memory) (initial : CPU) : Prop where
  start : ∀ later, SystemRegistersAgree entry later → LoadGrant later memory (initial.reg 10) 8
  count : ∀ later, SystemRegistersAgree entry later → LoadGrant later memory (initial.reg 10 + 8#64) 8
  payload : ∀ later, SystemRegistersAgree entry later → ∀ offset : Nat,
    offset < (payloadCount memory initial).toNat →
    LoadGrant later memory (payloadStart memory initial + BitVec.ofNat 64 offset) 1
  table : ∀ later, SystemRegistersAgree entry later → ∀ index : Fin 256,
    LoadGrant later memory (tableAddress initial index) 4
  tableImage : ∀ index : Fin 256, memory.read32 (tableAddress initial index) =
    (SnappyModels.Crc32c.tableWords[index.val]!).toBitVec
  output : ∀ later, SystemRegistersAgree entry later → StoreGrant later (initial.reg 11) 8

theorem ram_after {before after : RegisterMachine} {memory : Memory}
    (ram : RAMAgrees memory before) (same : after.mem = before.mem) : RAMAgrees memory after := by
  intro address mapped
  rw [same]
  exact ram address mapped

theorem seeded_keeps {entry m : RegisterMachine} (held : SystemRegistersAgree entry m)
    (next : Addr) : SystemRegistersAgree entry (setNextPC m next) :=
  held.trans (SystemRegistersAgree.setNextPC m next)

end Snappy.Crc32c.RISCV64
