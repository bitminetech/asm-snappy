import SnappyProofs.Uncompress.RISCV64Path
import SnappyProofs.UncompressBlock.RISCV64Entry

import SnappyProofs.GetUncompressedLength.RISCV64Expected
noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile LoadedSite)
open Snappy.ReadLength.RISCV64 (Region Event ReadGrant WriteGrant)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree)

structure Placement where
  code : Addr
  header : Region
  input : Region
  output : Addr
  capacity : Nat
  stack : Region
  bytes : List UInt8
  deriving DecidableEq

def Placement.outputRegion (p : Placement) : Region := ⟨p.output, max p.capacity 8⟩
def Placement.stackAt (p : Placement) (offset : Nat) : Addr := p.stack.base + BitVec.ofNat 64 offset
def Placement.outputCapacity (p : Placement) : Region := ⟨p.output, 8⟩
def Placement.source (p : Placement) (used : Nat) : Region :=
  ⟨p.input.base + BitVec.ofNat 64 used, p.input.size - used⟩
def Placement.destination (p : Placement) (n : Nat) : Region := ⟨p.output + 24#64, n⟩

structure Invocation where
  place : Placement
  machine : RegisterMachine
  view : CPU
  memory : Memory

def Readable (p : Placement) (address : Addr) (width : Nat) : Prop :=
  p.header.contains address width ∨ p.input.contains address width ∨
    p.stack.contains address width ∨ p.outputRegion.contains address width

def Writable (p : Placement) (address : Addr) (width : Nat) : Prop :=
  p.stack.contains address width ∨ p.outputRegion.contains address width

def CodeCells (p : Placement) (start current : Memory) : Prop :=
  ∀ address, (wrapperCode p.code).contains address 1 ∨ (readerCode p.code).contains address 1 ∨
    (decoderCode p.code).contains address 1 → current.cells address = start.cells address

structure Grants (start : Invocation) : Prop where
  read : ∀ state (memory : Memory) a width, SystemRegistersAgree start.machine state →
    PermissionsAgree start.memory memory → Readable start.place a width →
    (width = 1 ∨ width = 8 ∧ a.toNat % 8 = 0) → ReadGrant memory state a width
  write : ∀ state (memory : Memory) a width, SystemRegistersAgree start.machine state →
    PermissionsAgree start.memory memory → Writable start.place a width →
    (width = 1 ∨ width = 8 ∧ a.toNat % 8 = 0) → WriteGrant memory state a width
  outer : ∀ state memory offset, SystemRegistersAgree start.machine state →
    PermissionsAgree start.memory memory → RAMAgrees memory state → offset < 140 → offset % 2 = 0 →
    FetchGrants memory state (start.place.code + BitVec.ofNat 64 offset)
  reader : ∀ state memory offset, SystemRegistersAgree start.machine state →
    (∀ address, (readerCode start.place.code).contains address 1 →
      memory.cells address = start.memory.cells address) → RAMAgrees memory state → offset < 74 →
    FetchGrants memory state (readerBase start.place.code + BitVec.ofNat 64 offset)
  decoder : ∀ state memory offset, SystemRegistersAgree start.machine state →
    PermissionsAgree start.memory memory → RAMAgrees memory state → offset < 302 → offset % 2 = 0 →
    FetchGrants memory state (decoderBase start.place.code + BitVec.ofNat 64 offset)

structure Entry (start : Invocation) : Prop where
  geometry : Geometry start.place.code
  headerValid : start.place.header.valid
  inputValid : start.place.input.valid
  outputValid : start.place.outputRegion.valid
  stackValid : start.place.stack.valid
  headerSize : 24 ≤ start.place.header.size
  inputSize : start.place.bytes.length = start.place.input.size
  inputEnd : start.place.input.base.toNat + start.place.input.size < 2 ^ 64
  outputEnd : start.place.outputRegion.base.toNat + start.place.outputRegion.size < 2 ^ 64
  stackSize : start.place.stack.size = 112
  stackTop : start.view.reg 2 = start.place.stackAt 112
  stackAlign : start.place.stack.base.toNat % 16 = 0
  headerAlign : start.place.header.base.toNat % 8 = 0
  outputAlign : start.place.output.toNat % 8 = 0
  codeAlign : start.place.code.toNat % 4 = 0
  linkAlign : (start.view.reg 1).toNat % 2 = 0
  linkOutside : Terminal start.place.code (start.view.reg 1)
  stackSeparate : ∀ area ∈ [wrapperCode start.place.code, readerCode start.place.code, decoderCode start.place.code,
    start.place.header, start.place.input, start.place.outputRegion], start.place.stack.disjoint area
  outputSeparate : ∀ area ∈ [wrapperCode start.place.code, readerCode start.place.code, decoderCode start.place.code,
    start.place.header, start.place.input], start.place.outputRegion.disjoint area
  wrapperExec : start.memory.canExec start.place.code 140 = true
  readerExec : start.memory.canExec (readerBase start.place.code) 76 = true
  decoderExec : start.memory.canExec (decoderBase start.place.code) 304 = true
  inputRead : start.memory.canRead start.place.input.base start.place.input.size = true
  stackRead : start.memory.canRead start.place.stack.base 112 = true
  stackWrite : start.memory.canWrite start.place.stack.base 112 = true
  outputRead : start.memory.canRead start.place.output start.place.outputRegion.size = true
  outputWrite : start.memory.canWrite start.place.output start.place.outputRegion.size = true
  grants : Grants start
  headerArg : start.view.reg 10 = start.place.header.base
  outputArg : start.view.reg 11 = start.place.output
  payloadOffset : start.place.header.base + start.memory.read64 (start.place.header.base + 8#64) =
    start.place.input.base
  count : (start.memory.read64 (start.place.header.base + 16#64)).toNat = start.place.bytes.length
  capacityWord : (start.memory.read64 start.place.output).toNat = start.place.capacity
  data : ∀ i b, start.place.bytes[i]? = some b →
    start.memory.read8 (start.place.input.base + BitVec.ofNat 64 i) = b.toBitVec
  wrapperImage : ∀ site ∈ sites, LoadedSite start.memory (start.place.code + BitVec.ofNat 64 site.1) site
  readerImage : ∀ i b, Snappy.ReadLength.Image.riscv64Instructions.flatten[i]? = some b →
    start.memory.read8 (readerBase start.place.code + BitVec.ofNat 64 i) = b.toBitVec
  decoderImage : ∀ site ∈ Snappy.UncompressBlock.RISCV64.sites,
    LoadedSite start.memory (decoderBase start.place.code + BitVec.ofNat 64 site.1) site
  registers : RegistersAgree start.machine start.view
  ram : RAMAgrees start.memory start.machine
  bare : BareMachine start.machine
  decode : DecodeProfile start.machine
  pc : start.view.pc = start.place.code

def Untouched (r : Reg) : Prop :=
  r = 3#5 ∨ r = 4#5 ∨ r = 8#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 27#5

instance (r : Reg) : Decidable (Untouched r) := by
  unfold Untouched
  infer_instance

def Keeps (before after : CPU) : Prop := ∀ r, Untouched r → after.reg r = before.reg r

theorem keepsWrite (cpu : CPU) (r : Reg) (value : Addr) (scratch : ¬Untouched r) : Keeps cpu (cpu.put r value) := by
  intro reg kept
  have apart : reg ≠ r := fun eq => scratch (eq ▸ kept)
  rw [reg_put]
  by_cases zero : reg = (0 : Reg)
  · subst reg
    simp [CPU.reg]
  · rw [ite_eq_right zero, ite_eq_right apart]

theorem keepsSetPC {before after : CPU} (retained : Keeps before after) (pc : Addr) :
    Keeps before {after with pc := pc} := retained

structure Cursor (start : Invocation) where
  machine : RegisterMachine
  cpu : CPU
  memory : Memory
  registers : RegistersAgree machine cpu
  ram : RAMAgrees memory machine
  system : SystemRegistersAgree start.machine machine
  permissions : PermissionsAgree start.memory memory
  cells : ∀ a, ¬Writable start.place a 1 → memory.cells a = start.memory.cells a
  abi : Keeps start.view cpu
  raw : ∀ a, ¬Writable start.place a 1 → machine.mem.get? a.toNat = start.machine.mem.get? a.toNat

def startCursor {start : Invocation} (entry : Entry start) : Cursor start :=
  ⟨start.machine, start.view, start.memory, entry.registers, entry.ram, fun _ _ => rfl,
    ⟨fun _ _ read => read, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def Runs (start final : Invocation) (steps : Nat) (trace : List Event) : Prop :=
  final = {start with machine := final.machine} ∧ trace.length = steps ∧
  final.machine.regs.get? .PC = some (start.view.reg 1) ∧
  Path start.place.code trace start.machine final.machine

theorem completed_unique {s a b : Invocation} {m n : Nat} {left right : List Event}
    (entry : Entry s) (one : Runs s a m left) (two : Runs s b n right) :
    a = b ∧ m = n ∧ left = right := by
  obtain ⟨machines, trace⟩ := one.2.2.2.unique entry.geometry entry.linkOutside two.2.2.2 one.2.2.1 two.2.2.1
  exact ⟨one.1.trans ((congrArg (fun k => {s with machine := k}) machines).trans two.1.symm),
    one.2.1.symm.trans ((congrArg List.length trace).trans two.2.1), trace⟩

end Snappy.Uncompress.RISCV64
