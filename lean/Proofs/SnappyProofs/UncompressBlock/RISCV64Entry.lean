import SnappyProofs.UncompressBlock.RISCV64Path
import SnappyProofs.ARM64Memory

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile LoadedSite Site)
open Snappy.ReadLength.RISCV64 (Event Region ReadGrant WriteGrant)

structure Placement where
  code : Addr
  sourceHeader : Region
  outputHeader : Region
  source : Region
  output : Region
  input : List UInt8

structure View where
  machine : RegisterMachine
  registers : CPU
  memory : Memory

structure Invocation where
  place : Placement
  start : View

def PermittedRead (p : Placement) (address : Addr) (width : Nat) : Prop :=
  p.sourceHeader.contains address width ∨ p.outputHeader.contains address width ∨
    p.source.contains address width ∨ p.output.contains address width

def PermittedWrite (p : Placement) (address : Addr) (width : Nat) : Prop :=
  p.output.contains address width

def PermissionsPreserved (before after : Memory) : Prop :=
  (∀ a n, before.canRead a n = true → after.canRead a n = true) ∧
  (∀ a n, after.canWrite a n = before.canWrite a n) ∧
  (∀ a n, after.canExec a n = before.canExec a n)

/-- Platform grants describe ordinary RAM and remain valid after a private byte
store. Executable, shared read-only and exclusively owned output regions are
independently allocated by the caller and loader. -/
structure Grants (call : Invocation) : Prop where
  read : ∀ machine memory address width, SystemRegistersAgree call.start.machine machine →
    PermissionsPreserved call.start.memory memory → PermittedRead call.place address width →
    (width = 1 ∨ width = 8 ∧ address.toNat % 8 = 0) → ReadGrant memory machine address width
  write : ∀ machine memory address, SystemRegistersAgree call.start.machine machine →
    PermissionsPreserved call.start.memory memory → PermittedWrite call.place address 1 →
    WriteGrant memory machine address 1
  fetch : ∀ machine memory offset, SystemRegistersAgree call.start.machine machine →
    PermissionsPreserved call.start.memory memory → RAMAgrees memory machine →
    offset < 302 → offset % 2 = 0 →
    FetchGrants memory machine (call.place.code + BitVec.ofNat 64 offset)

structure Entry (call : Invocation) : Prop where
  codeValid : (codeRegion call.place.code).valid
  sourceHeaderValid : call.place.sourceHeader.valid
  outputHeaderValid : call.place.outputHeader.valid
  sourceValid : call.place.source.valid
  outputValid : call.place.output.valid
  sourceHeaderSize : call.place.sourceHeader.size = 16
  outputHeaderSize : call.place.outputHeader.size = 16
  sourceEnd : call.place.source.base.toNat + call.place.source.size < 2 ^ 64
  outputEnd : call.place.output.base.toNat + call.place.output.size < 2 ^ 64
  sourceAlignment : call.place.sourceHeader.base.toNat % 8 = 0
  outputAlignment : call.place.outputHeader.base.toNat % 8 = 0
  codeAlignment : call.place.code.toNat % 4 = 0
  linkAlignment : (call.start.registers.reg 1).toNat % 2 = 0
  stackAlignment : (call.start.registers.reg 2).toNat % 16 = 0
  linkOutside : ¬(codeRegion call.place.code).contains (call.start.registers.reg 1) 1
  returnExecutable : call.start.memory.canExec (call.start.registers.reg 1) 2 = true
  executable : call.start.memory.canExec call.place.code 304 = true
  separated : ∀ borrowed ∈ [codeRegion call.place.code, call.place.sourceHeader,
    call.place.outputHeader, call.place.source], call.place.output.disjoint borrowed
  sourceArgument : call.start.registers.reg 10 = call.place.sourceHeader.base
  outputArgument : call.start.registers.reg 11 = call.place.outputHeader.base
  sourcePointer : call.start.memory.read64 call.place.sourceHeader.base = call.place.source.base
  outputPointer : call.start.memory.read64 call.place.outputHeader.base = call.place.output.base
  sourceCount : call.start.memory.read64 (call.place.sourceHeader.base + 8#64) =
    BitVec.ofNat 64 call.place.source.size
  outputCount : call.start.memory.read64 (call.place.outputHeader.base + 8#64) =
    BitVec.ofNat 64 call.place.output.size
  inputSize : call.place.input.length = call.place.source.size
  inputBytes : ∀ index (inside : index < call.place.input.length),
    call.start.memory.read8 (call.place.source.base + BitVec.ofNat 64 index) =
      (call.place.input[index]'inside).toBitVec
  image : ∀ site ∈ sites, LoadedSite call.start.memory (call.place.code + BitVec.ofNat 64 site.1) site
  registers : RegistersAgree call.start.machine call.start.registers
  ram : RAMAgrees call.start.memory call.start.machine
  bare : BareMachine call.start.machine
  decode : DecodeProfile call.start.machine
  pc : call.start.registers.pc = call.place.code
  grants : Grants call

structure Live (call : Invocation) (current : View) : Prop where
  registers : RegistersAgree current.machine current.registers
  ram : RAMAgrees current.memory current.machine
  system : SystemRegistersAgree call.start.machine current.machine
  permissions : PermissionsPreserved call.start.memory current.memory
  cells : ∀ address, ¬PermittedWrite call.place address 1 →
    current.memory.cells address = call.start.memory.cells address
  raw : ∀ address, ¬PermittedWrite call.place address 1 →
    current.machine.mem.get? address.toNat = call.start.machine.mem.get? address.toNat

theorem Live.initial {call : Invocation} (entry : Entry call) : Live call call.start :=
  ⟨entry.registers, entry.ram, fun _ _ => rfl, ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩

def modeledReference (call : Invocation) := SnappyReference.uncompressBlock call.place.input call.place.output.size

end Snappy.UncompressBlock.RISCV64
