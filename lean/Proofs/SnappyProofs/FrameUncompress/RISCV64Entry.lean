import SnappyProofs.FrameUncompress.RISCV64Path
import SnappyProofs.UncompressBlock.RISCV64Entry
import SnappyProofs.GetUncompressedLength.RISCV64Expected
import SnappyModels.Crc32cTable

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile LoadedSite)
open Snappy.ReadLength.RISCV64 (Event Region ReadGrant WriteGrant)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree)

structure Placement where
  code : Addr
  stack : Addr
  input : Addr
  data : Addr
  wanted : Addr
  output : Addr
  consumed : Addr
  bytes : ByteArray
  length : Nat
  capacity : Nat

structure Invocation where
  place : Placement
  machine : RegisterMachine
  memory : Memory
  view : CPU

def Placement.wrapperCode (p : Placement) : Region := ⟨p.code, 498⟩
def Placement.readerCode (p : Placement) : Region := ⟨readerBase p.code, 74⟩
def Placement.blockCode (p : Placement) : Region := ⟨blockBase p.code, 302⟩
def Placement.crcCode (p : Placement) : Region := ⟨crcBase p.code, 98⟩
def Placement.codeRegions (p : Placement) : List Region := [p.wrapperCode, p.readerCode, p.blockCode, p.crcCode]
def Placement.executable (p : Placement) : List Region :=
  [⟨p.code, 500⟩, ⟨readerBase p.code, 76⟩, ⟨blockBase p.code, 304⟩, ⟨crcBase p.code, 100⟩]
def Placement.table (p : Placement) : Region :=
  ⟨crcBase p.code + BitVec.ofNat 64 Snappy.Crc32c.RISCV64.tableOffset, 1024⟩

def Placement.header (p : Placement) : Region := ⟨p.input, 24⟩
def Placement.encoded (p : Placement) : Region := ⟨p.data, p.bytes.size⟩
def Placement.wantedWord (p : Placement) : Region := ⟨p.wanted, 8⟩
def Placement.frame (p : Placement) : Region := ⟨p.stack, 128⟩
def Placement.outputBytes (p : Placement) : Region := ⟨p.output, max 8 p.capacity⟩
def Placement.consumedWord (p : Placement) : Region := ⟨p.consumed, 8⟩
def Placement.borrowed (p : Placement) : List Region := [p.header, p.encoded, p.wantedWord, p.table]
def Placement.mutable (p : Placement) : List Region := [p.frame, p.outputBytes, p.consumedWord]

def Within (regions : List Region) (a : Addr) (width : Nat) : Prop := ∃ region ∈ regions, region.contains a width

def ByteAligned (a : Addr) (width : Nat) : Prop :=
  width = 1 ∨ width = 4 ∧ a.toNat % 4 = 0 ∨ width = 8 ∧ a.toNat % 8 = 0

structure Grants (start : Invocation) : Prop where
  read : ∀ (state : RegisterMachine) (memory : Memory) address width, SystemRegistersAgree start.machine state →
    PermissionsAgree start.memory memory → Within (start.place.borrowed ++ start.place.mutable) address width →
    ByteAligned address width → ReadGrant memory state address width
  write : ∀ (state : RegisterMachine) (memory : Memory) address width, SystemRegistersAgree start.machine state →
    PermissionsAgree start.memory memory → Within start.place.mutable address width →
    ByteAligned address width → WriteGrant memory state address width
  fetch : ∀ (state : RegisterMachine) (memory : Memory) pc, SystemRegistersAgree start.machine state →
    PermissionsAgree start.memory memory → RAMAgrees memory state → Within start.place.codeRegions pc 1 →
    Sail.BitVec.access pc 0 = 0#1 → FetchGrants memory state pc

  /-- The already-audited length reader shares the loader's immutable executable
  mapping across its two private scratch stores. -/
  readerFetch : ∀ (state : RegisterMachine) (memory : Memory) offset,
    SystemRegistersAgree start.machine state → RAMAgrees memory state →
    (∀ addr, (⟨readerBase start.place.code, 76⟩ : Region).contains addr 1 →
      memory.cells addr = start.memory.cells addr) →
    offset < 74 → FetchGrants memory state (readerBase start.place.code + BitVec.ofNat 64 offset)
  /-- CRC fetch authority depends on the unchanged executable mapping and
  system registers. Its forked local proof supplies RAM agreement separately. -/
  crcFetch : ∀ (state : RegisterMachine) (memory : Memory) pc,
    SystemRegistersAgree start.machine state → PermissionsAgree start.memory memory →
    start.place.crcCode.contains pc 1 → Sail.BitVec.access pc 0 = 0#1 → FetchGrants memory state pc

structure Entry (start : Invocation) : Prop where
  mapped : ∀ area ∈ start.place.executable ++ start.place.borrowed ++ start.place.mutable, area.valid
  dataEnd : start.place.data.toNat + start.place.bytes.size < 2 ^ 64
  outputEnd : start.place.output.toNat + start.place.outputBytes.size < 2 ^ 64
  frameEnd : start.place.stack.toNat + 128 < 2 ^ 64
  codeAlign : start.place.code.toNat % 4 = 0
  stackAlign : start.place.stack.toNat % 16 = 0
  inputAlign : start.place.input.toNat % 8 = 0
  wantedAlign : start.place.wanted.toNat % 8 = 0
  outputAlign : start.place.output.toNat % 8 = 0
  consumedAlign : start.place.consumed.toNat % 8 = 0
  linkAlign : (start.view.reg 1).getLsbD 0 = false
  linkOutside : ¬Within start.place.codeRegions (start.view.reg 1) 1
  codeSeparate : start.place.codeRegions.Pairwise Region.disjoint
  mutableSeparate : start.place.mutable.Pairwise Region.disjoint
  writeSeparate : ∀ area ∈ start.place.mutable, ∀ other ∈ start.place.executable ++ start.place.borrowed, area.disjoint other
  readable : ∀ area ∈ start.place.borrowed ++ start.place.mutable, start.memory.canRead area.base area.size = true
  writable : ∀ area ∈ start.place.mutable, start.memory.canWrite area.base area.size = true
  executable : ∀ area ∈ start.place.executable, start.memory.canExec area.base area.size = true
  grants : Grants start
  stackArg : start.view.reg 2 = start.place.stack + 128#64
  inputArg : start.view.reg 10 = start.place.input
  wantedArg : start.view.reg 11 = start.place.wanted
  outputArg : start.view.reg 12 = start.place.output
  consumedArg : start.view.reg 13 = start.place.consumed
  offsetWord : start.place.input + start.memory.read64 (start.place.input + 8#64) = start.place.data
  countWord : (start.memory.read64 (start.place.input + 16#64)).toNat = start.place.bytes.size
  wantedWord : (start.memory.read64 start.place.wanted).toNat = start.place.length
  capacityWord : (start.memory.read64 start.place.output).toNat = start.place.capacity
  source : ∀ i (inRange : i < start.place.bytes.size),
    start.memory.read8 (start.place.data + BitVec.ofNat 64 i) = (start.place.bytes[i]'inRange).toBitVec
  wrapperImage : ∀ row ∈ sites, LoadedSite start.memory (start.place.code + BitVec.ofNat 64 row.offset) row
  readerImage : ∀ i b, Snappy.ReadLength.Image.riscv64Instructions.flatten[i]? = some b →
    start.memory.read8 (readerBase start.place.code + BitVec.ofNat 64 i) = b.toBitVec
  blockImage : ∀ row ∈ Snappy.UncompressBlock.RISCV64.sites,
    LoadedSite start.memory (blockBase start.place.code + BitVec.ofNat 64 row.offset) row
  crcImage : ∀ row ∈ Snappy.Crc32c.RISCV64.sites,
    LoadedSite start.memory (crcBase start.place.code + BitVec.ofNat 64 row.offset) row
  crcTable : ∀ i : Fin 256, start.memory.read32 (start.place.table.base + BitVec.ofNat 64 (4 * i.val)) =
    (SnappyModels.Crc32c.tableWords[i.val]!).toBitVec
  registers : RegistersAgree start.machine start.view
  ram : RAMAgrees start.memory start.machine
  bare : BareMachine start.machine
  decode : DecodeProfile start.machine
  pc : start.view.pc = start.place.code

def Runs (start finish : Invocation) (steps : Nat) (trace : List Event) : Prop :=
  finish.place = start.place ∧ steps = trace.length ∧ finish.view.pc = start.view.reg 1 ∧
    RegistersAgree finish.machine finish.view ∧ RAMAgrees finish.memory finish.machine ∧
    Path start.place.code trace start.machine finish.machine

end Snappy.FrameUncompress.RISCV64
