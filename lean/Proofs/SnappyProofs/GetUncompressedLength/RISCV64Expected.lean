import SnappyProofs.GetUncompressedLength.RISCV64Path
import SnappyProofs.ReadLength.RISCV64Expected

noncomputable section

namespace Snappy.GetUncompressedLength.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region Access ReadGrant WriteGrant)
open Snappy.Crc32c.RISCV64 (DecodeProfile LoadedSite)

structure Placement where
  code : Addr
  header : Region
  payload : Region
  output : Region
  stack : Region
  bytes : List UInt8
  deriving DecidableEq

def readerDelta : Addr := -0x730
def Placement.readerBase (p : Placement) : Addr := p.code + readerDelta
def Placement.wrapperCode (p : Placement) : Region := CodeRegion p.code
def Placement.readerCode (p : Placement) : Region := CodeRegion p.readerBase
def Placement.stackAt (p : Placement) (offset : Nat) : Addr := p.stack.base + BitVec.ofNat 64 offset
def Placement.outputWord (p : Placement) : Region := ⟨p.output.base, 8⟩

structure Invocation where
  place : Placement
  machine : RegisterMachine
  view : CPU
  memory : Memory

def PermittedRead (p : Placement) (addr : Addr) (size : Nat) : Prop :=
  p.header.contains addr size ∨ p.payload.contains addr size ∨ p.stack.contains addr size

def PermittedWrite (p : Placement) (addr : Addr) (size : Nat) : Prop :=
  p.stack.contains addr size ∨ p.outputWord.contains addr size

def PermissionsAgree (before after : Memory) : Prop :=
  (∀ a n, before.canRead a n = true → after.canRead a n = true) ∧
  (∀ a n, after.canWrite a n = before.canWrite a n) ∧
  (∀ a n, after.canExec a n = before.canExec a n)

def ExecutableCellsAgree (start : Invocation) (current : Memory) : Prop :=
  ∀ a, start.place.wrapperCode.contains a 1 ∨ start.place.readerCode.contains a 1 →
    current.cells a = start.memory.cells a

/-- Ordinary-RAM permissions are supplied by the Linux scalar loader.
The wrapper's writes preserve the permission map and both executable images. -/
structure Grants (start : Invocation) : Prop where
  read : ∀ state memory address size, SystemRegistersAgree start.machine state →
    PermissionsAgree start.memory memory → PermittedRead start.place address size →
    (size = 1 ∨ size = 8 ∧ address.toNat % 8 = 0) → ReadGrant memory state address size
  write : ∀ state memory address, SystemRegistersAgree start.machine state →
    PermissionsAgree start.memory memory → PermittedWrite start.place address 8 →
    address.toNat % 8 = 0 → WriteGrant memory state address 8
  outerFetch : ∀ state memory offset, SystemRegistersAgree start.machine state →
    (∀ a, start.place.wrapperCode.contains a 1 → memory.cells a = start.memory.cells a) →
    RAMAgrees memory state → offset < 74 →
    FetchGrants memory state (start.place.code + BitVec.ofNat 64 offset)
  innerFetch : ∀ state memory offset, SystemRegistersAgree start.machine state →
    (∀ a, start.place.readerCode.contains a 1 → memory.cells a = start.memory.cells a) →
    RAMAgrees memory state → offset < 74 →
    FetchGrants memory state (start.place.readerBase + BitVec.ofNat 64 offset)

structure Entry (start : Invocation) : Prop where
  geometry : CodeGeometry start.place.code start.place.readerBase
  valid : ∀ r ∈ [start.place.header, start.place.payload, start.place.output, start.place.stack], r.valid
  headerSize : 24 ≤ start.place.header.size
  payloadSize : start.place.bytes.length ≤ start.place.payload.size
  outputSize : 8 ≤ start.place.output.size
  stackSize : start.place.stack.size = 112
  stackTop : start.view.reg 2 = start.place.stackAt 112
  stackAlign : start.place.stack.base.toNat % 16 = 0
  headerAlign : start.place.header.base.toNat % 8 = 0
  outputAlign : start.place.output.base.toNat % 8 = 0
  codeAlign : start.place.code.toNat % 4 = 0
  returnAlign : (start.view.reg 1).toNat % 2 = 0
  returnOutside : ¬start.place.wrapperCode.contains (start.view.reg 1) 1 ∧
    ¬start.place.readerCode.contains (start.view.reg 1) 1
  stackSeparate : ∀ r ∈ [start.place.wrapperCode, start.place.readerCode, start.place.header,
    start.place.payload, start.place.output], start.place.stack.disjoint r
  outputSeparate : ∀ r ∈ [start.place.wrapperCode, start.place.readerCode, start.place.header,
    start.place.payload], start.place.output.disjoint r
  wrapperExec : start.memory.canExec start.place.code 76 = true
  readerExec : start.memory.canExec start.place.readerBase 76 = true
  stackRead : start.memory.canRead start.place.stack.base 112 = true
  stackWrite : start.memory.canWrite start.place.stack.base 112 = true
  outputWrite : start.memory.canWrite start.place.output.base 8 = true
  grants : Grants start
  headerArg : start.view.reg 10 = start.place.header.base
  outputArg : start.view.reg 11 = start.place.output.base
  payloadOffset : start.place.header.base + start.memory.read64 (start.place.header.base + 8#64) =
    start.place.payload.base
  count : (start.memory.read64 (start.place.header.base + 16#64)).toNat = start.place.bytes.length
  bytes : ∀ i b, start.place.bytes[i]? = some b →
    start.memory.read8 (start.place.payload.base + BitVec.ofNat 64 i) = b.toBitVec
  wrapperImage : ∀ site ∈ sites, LoadedSite start.memory (start.place.code + BitVec.ofNat 64 site.1) site
  readerImage : ∀ i b, Snappy.ReadLength.Image.riscv64Instructions.flatten[i]? = some b →
    start.memory.read8 (start.place.readerBase + BitVec.ofNat 64 i) = b.toBitVec
  registers : RegistersAgree start.machine start.view
  ram : RAMAgrees start.memory start.machine
  bare : BareMachine start.machine
  decoder : DecodeProfile start.machine
  pc : start.view.pc = start.place.code

def Runs (start final : Invocation) (steps : Nat) (trace : List Event) : Prop :=
  final = {start with machine := final.machine} ∧ trace.length = steps ∧
  final.machine.regs.get? .PC = some (start.view.reg 1) ∧
  Path start.place.code start.place.readerBase trace start.machine final.machine

def ResultPost (start final : Invocation) : Prop :=
  match SnappyReference.getUncompressedLength ⟨start.place.bytes.toArray⟩ with
  | .ok length => readGpr final.machine 10 = some 0#64 ∧
      ∀ i < 8, final.machine.mem.get? (start.place.output.base.toNat + i) =
        some ((BitVec.ofNat 64 length >>> (8 * i)).setWidth 8)
  | .error _ => readGpr final.machine 10 = some 2#64 ∧
      ∀ a : Addr, start.place.output.contains a 1 → final.machine.mem.get? a.toNat = start.machine.mem.get? a.toNat

def permitted (p : Placement) (a : Access) : Prop :=
  match a.kind with
  | .fetch => p.wrapperCode.contains a.address a.size ∨ p.readerCode.contains a.address a.size
  | .read => PermittedRead p a.address a.size
  | .write => PermittedWrite p a.address a.size

def MemoryOutside (start final : Invocation) : Prop :=
  ∀ a : Addr, ¬PermittedWrite start.place a 1 → final.machine.mem.get? a.toNat = start.machine.mem.get? a.toNat

def Footprint (start final : Invocation) (trace : List Event) : Prop :=
  (∀ event ∈ trace, ∀ item ∈ event, permitted start.place item) ∧ MemoryOutside start final

def PreservedReg (r : Reg) : Prop :=
  r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ (18 ≤ r.toNat ∧ r.toNat ≤ 27)

def ABI (start final : Invocation) : Prop :=
  final.machine.regs.get? .PC = some (start.view.reg 1) ∧
  ∀ r, PreservedReg r → readGpr final.machine r = some (start.view.reg r)

def PublicEq (a b : Invocation) : Prop :=
  a.place.code = b.place.code ∧ a.place.header = b.place.header ∧ a.place.payload = b.place.payload ∧
  a.place.output = b.place.output ∧ a.place.stack = b.place.stack ∧ a.place.bytes.length = b.place.bytes.length ∧
  a.place.bytes.take 5 = b.place.bytes.take 5 ∧ a.view.reg 1 = b.view.reg 1

def OutcomeEq (a b : Invocation) : Prop :=
  readGpr a.machine 10 = readGpr b.machine 10 ∧ a.machine.regs.get? .PC = b.machine.regs.get? .PC ∧
  (readGpr a.machine 10 = some 0#64 → ∀ i < 8,
    a.machine.mem.get? (a.place.output.base.toNat + i) = b.machine.mem.get? (b.place.output.base.toNat + i))

/-- The native caller reserves its frame and result exclusively for the
invocation. Code, header and payload can be shared with read-only peers. -/
def PermittedConcurrentAccess (p : Placement) (other : Access) : Prop :=
  ∀ i < other.size,
    let byte := other.address + BitVec.ofNat 64 i
    ¬p.stack.contains byte 1 ∧ ¬p.output.contains byte 1 ∧
      (other.kind = .write → ¬p.wrapperCode.contains byte 1 ∧ ¬p.readerCode.contains byte 1 ∧
        ¬p.header.contains byte 1 ∧ ¬p.payload.contains byte 1)

def Effects (start final : Invocation) : Prop :=
  SystemRegistersAgree start.machine final.machine ∧
    ∀ steps trace, Runs start final steps trace →
      ∀ access ∈ trace.flatten, ∀ other, PermittedConcurrentAccess start.place other →
        ¬Snappy.ReadLength.RISCV64.conflicts access other

def contract : SnappyProofs.CoreContract Invocation (List Event) where
  entry := Entry
  runs := Runs
  bound := fun _ => 117
  reference := ResultPost
  footprint := Footprint
  abi := ABI
  effects := Effects
  publicEq := PublicEq
  protectedEq := PublicEq
  sameOutcome := OutcomeEq

end Snappy.GetUncompressedLength.RISCV64
