import SnappyProofs.Crc32c.RISCV64Replay

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open SnappyProofs.RISCV64Scalar

structure LoadGrant (m : RegisterMachine) (memory : Memory) (address : Addr) (n : Nat) : Prop where
  ordinary : ScalarDataRAM m address n
  physical : PhysicalRAM m address n (.Load .Data)
  mmio : (within_mmio_readable (.Physaddr address) n).run m = .ok false m
  read : memory.canRead address n = true

/-- The data instructions in the linked CRC routine. -/
inductive Load where
  | start
  | count
  | byte
  | table

def Load.bytes : Load → Nat
  | .start | .count => 2
  | _ => 4

def Load.width : Load → Width
  | .start | .count => .double
  | .byte => .byte
  | .table => .word

def Load.address (s : CPU) : Load → Addr
  | .start => s.reg 10
  | .count => s.reg 10 + 8#64
  | .byte => s.reg 12
  | .table => s.reg 5

def Load.dst : Load → Reg
  | .start => 12
  | .count => 13
  | .byte | .table => 5

def Load.ast : Load → instruction
  | .start => .C_LD (0, .Cregidx 2, .Cregidx 4)
  | .count => .C_LD (1, .Cregidx 2, .Cregidx 5)
  | .byte => .LOAD (0, .Regidx 12, .Regidx 5, true, 1)
  | .table => .LOAD (0, .Regidx 5, .Regidx 5, true, 4)

def Load.value (memory : Memory) (s : CPU) (load : Load) : Addr :=
  match load with
  | .start | .count => memory.read64 (load.address s)
  | .byte => (memory.read8 (load.address s)).setWidth 64
  | .table => (memory.read32 (load.address s)).setWidth 64

def Load.result (memory : Memory) (s : CPU) (load : Load) : CPU :=
  (s.put load.dst (load.value memory s)).advance load.bytes

private theorem address_zero (s : CPU) (r : Reg) :
    s.reg r + (0 : BitVec 12).signExtend 64 = s.reg r := by
  rw [show (0 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]

theorem Load.retired (load : Load) (memory : Memory) (s : CPU) (m : RegisterMachine)
    (view : RegistersAgree m s) (ram : RAMAgrees memory m)
    (bare : BareMachine (setNextPC m (s.advance load.bytes).pc))
    (granted : LoadGrant (setNextPC m (s.advance load.bytes).pc) memory (load.address s) load.width.bytes) :
    RegisterRetires m load.bytes load.ast (load.result memory s) := by
  cases load with
  | start =>
    apply retire_expanded_register_write m s view 2 _
      (.LOAD (0, .Regidx 10, .Regidx 12, false, 8)) 12 (memory.read64 (s.reg 10))
    · rfl
    · have exactLoad := execute_LOAD_RAM _ s memory 10 12 0 .double bare
        (view.next (s.advance 2).pc) ram
      rw [address_zero] at exactLoad
      exact exactLoad granted.ordinary granted.physical granted.mmio granted.read
  | count =>
    apply retire_expanded_register_write m s view 2 _
      (.LOAD (8, .Regidx 10, .Regidx 13, false, 8)) 13 (memory.read64 (s.reg 10 + 8#64))
    · rfl
    · exact execute_LOAD_RAM _ s memory 10 13 8 .double bare (view.next (s.advance 2).pc)
        ram granted.ordinary granted.physical granted.mmio granted.read
  | byte =>
    apply retire_register_write m s view 4 _ 5 ((memory.read8 (s.reg 12)).setWidth 64)
    have exactLoad := execute_LOAD_RAM _ s memory 12 5 0 .byte bare
      (view.next (s.advance 4).pc) ram
    rw [address_zero] at exactLoad
    exact exactLoad granted.ordinary granted.physical granted.mmio granted.read
  | table =>
    apply retire_register_write m s view 4 _ 5 ((memory.read32 (s.reg 5)).setWidth 64)
    have exactLoad := execute_LWU_RAM _ s memory 5 5 0 bare
      (view.next (s.advance 4).pc) ram
    rw [address_zero] at exactLoad
    exact exactLoad granted.ordinary granted.physical granted.mmio granted.read

theorem fetch_load {entry m : RegisterMachine} {s : CPU} {memory : Memory} {base : Addr}
    (code : CallCode entry memory base) (profile : DecodeProfile entry)
    (bare : BareMachine entry) (view : RegistersAgree m s) (same : SystemRegistersAgree entry m)
    (ram : RAMAgrees memory m) (load : Load) (site : Site)
    (registered : site ∈ sites) (wherePC : s.pc = base + BitVec.ofNat 64 site.offset)
    (width : site.encoding.bytes.length = load.bytes) (ast : site.instruction = load.ast)
    (granted : LoadGrant (setNextPC m (s.advance load.bytes).pc) memory (load.address s) load.width.bytes) :
    ∃ after, FetchedRun base m [site] after ∧ RegistersAgree after (load.result memory s) ∧
      after.mem = m.mem ∧ SystemRegistersAgree m after := by
  have bareSeed := bare_after bare (same.trans (SystemRegistersAgree.setNextPC m (s.advance load.bytes).pc))
  obtain ⟨after, retired, projected, mem, held⟩ := load.retired memory s m view ram bareSeed granted
  have pc : m.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) := view.pc.trans (congrArg some wherePC)
  have transition : (retireScalar site.encoding.bytes.length site.instruction).run m = .ok true after := by
    rw [width, ast]
    exact retired
  have fetched := fetch_step code profile bare same ram registered pc transition
  exact ⟨after, FetchedRun.step pc fetched (FetchedRun.done base after), projected, mem, held⟩

end Snappy.Crc32c.RISCV64
