import SnappyProofs.FrameCompress.RISCV64Path
import SnappyModels.Crc32cTable
import SnappyReference.Frame

noncomputable section

namespace Snappy.FrameCompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile LoadedSite)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree)
open Snappy.ReadLength.RISCV64 (Region ReadGrant WriteGrant)
open Snappy.Compress.RISCV64

structure Placement where
  code : Addr
  input : Region
  output : Region
  scratch : Region
  stackBase : Addr
  offset : Nat
  inputCapacity : Nat
  outputCapacity : Nat
  scratchCapacity : Nat
  bytes : List UInt8

def requiredCapacity (p : Placement) : Nat := 24 + SnappyReference.frameBound p.bytes.length

/-- Lower-half virtual addresses of Linux RV64 loaders, including Sv57.
The Sail execution is instantiated with a flat view of these mappings. -/
def NativeExtent (r : Region) : Prop := r.base.toNat + r.size ≤ 2 ^ 56

def Placement.stackAt (p : Placement) (slot : Nat) : Addr := p.stackBase + BitVec.ofNat 64 slot
def Placement.stack (p : Placement) : Region := ⟨p.stackBase, 112⟩
def Placement.fullStack (p : Placement) : Region := ⟨p.stackBase - 96, 208⟩
def Placement.header (p : Placement) : Region := ⟨p.input.base, 24⟩
def Placement.payload (p : Placement) : Region :=
  ⟨p.input.base + BitVec.ofNat 64 p.offset, p.bytes.length⟩
def Placement.outputHeader (p : Placement) : Region := ⟨p.output.base, 24⟩
def Placement.outputPayload (p : Placement) : Region :=
  ⟨p.output.base + 24, p.outputCapacity - 24⟩
def Placement.scratchHeader (p : Placement) : Region := ⟨p.scratch.base, 8⟩
def Placement.scratchTable (p : Placement) : Region := ⟨p.scratch.base + 8, 32768⟩

def Placement.wrapperCode (p : Placement) : Region := ⟨p.code, 464⟩
def Placement.crcCode (p : Placement) : Region := ⟨crcBase p.code, 100⟩
def Placement.rawCode (p : Placement) (image : Encoder.Image) : Region := image.region (blockBase p.code)

def Placement.wrapperPC (p : Placement) : Region := ⟨p.code, 462⟩
def Placement.crcPC (p : Placement) : Region := ⟨crcBase p.code, 98⟩
def Placement.rawPC (p : Placement) (image : Encoder.Image) : Region := image.pcRegion (blockBase p.code)

def Placement.instructionRegions (p : Placement) (image : Encoder.Image) : List Region :=
  [p.wrapperPC, p.crcPC, p.rawPC image]

def Placement.executable (p : Placement) (image : Encoder.Image) : List Region :=
  [p.wrapperCode, p.crcCode, p.rawCode image]

def Placement.crcTable (p : Placement) : Region :=
  ⟨crcBase p.code + BitVec.ofNat 64 Snappy.Crc32c.RISCV64.tableOffset, 1024⟩

def Borrowed (p : Placement) (a : Addr) (width : Nat) : Prop :=
  p.header.contains a width ∨ p.payload.contains a width ∨
    p.scratchHeader.contains a width ∨ (⟨p.output.base, 8⟩ : Region).contains a width ∨ p.crcTable.contains a width

def ProducesOutput (p : Placement) : Prop :=
  109272 ≤ p.scratchCapacity ∧ requiredCapacity p ≤ p.outputCapacity

def Writable (p : Placement) (a : Addr) (width : Nat) : Prop :=
  p.fullStack.contains a width ∨
    (ProducesOutput p ∧ (⟨p.output.base + 8, 16⟩ : Region).contains a width) ∨
    (ProducesOutput p ∧ p.outputPayload.contains a width) ∨
    (ProducesOutput p ∧ (⟨p.scratch.base + 8, 109264⟩ : Region).contains a width)

def Readable (p : Placement) (a : Addr) (width : Nat) : Prop :=
  Borrowed p a width ∨ p.fullStack.contains a width ∨
    (ProducesOutput p ∧ (⟨p.scratch.base + 8, 109264⟩ : Region).contains a width)

structure Invocation where
  place : Placement
  machine : RegisterMachine
  view : CPU
  memory : Memory

structure Grants (image : Encoder.Image) (start : Invocation) : Prop where
  read : ∀ state memory a width, SystemRegistersAgree start.machine state →
    PermissionsAgree start.memory memory → Readable start.place a width →
    (width = 1 ∨ (width = 2 ∨ width = 4 ∨ width = 8) ∧ a.toNat % width = 0) →
      ReadGrant memory state a width
  write : ∀ state memory a width, SystemRegistersAgree start.machine state →
    PermissionsAgree start.memory memory → Writable start.place a width →
    (width = 1 ∨ (width = 2 ∨ width = 4 ∨ width = 8) ∧ a.toNat % width = 0) →
      WriteGrant memory state a width
  fetch : ∀ state memory region, SystemRegistersAgree start.machine state →
    region ∈ start.place.executable image → ∀ a, region.contains a 2 → a.toNat % 2 = 0 →
      FetchGrants memory state a

structure Entry (image : Encoder.Image) (start : Invocation) : Prop where
  native : ∀ region ∈ (start.place.executable image ++
    [start.place.input, start.place.output, start.place.scratch, start.place.fullStack, start.place.crcTable]), NativeExtent region
  separate : (start.place.instructionRegions image ++
    [start.place.input, start.place.output, start.place.scratch, start.place.fullStack, start.place.crcTable]).Pairwise Region.disjoint
  codeDataSeparate : ∀ code ∈ start.place.executable image,
    ∀ region ∈ [start.place.input, start.place.output, start.place.scratch, start.place.fullStack],
      code.disjoint region
  tableSeparate : ∀ a, Writable start.place a 1 → ¬start.place.crcTable.contains a 1
  fixed : ∀ a, Writable start.place a 1 →
    (¬start.place.input.contains a 1) ∧ (∀ region ∈ start.place.executable image, ¬region.contains a 1)
  outputGeometric : 8 ≤ start.place.output.size ∧ start.place.outputCapacity ≤ start.place.output.size
  inputGeometric : 24 ≤ start.place.offset ∧ start.place.offset % 8 = 0 ∧
    start.place.offset + start.place.bytes.length ≤ start.place.inputCapacity ∧
    start.place.inputCapacity ≤ start.place.input.size ∧ start.place.bytes.length < 2 ^ 64
  scratchGeometric : 8 ≤ start.place.scratch.size ∧ start.place.scratchCapacity ≤ start.place.scratch.size
  scratchEnd : start.place.scratch.base.toNat + start.place.scratch.size < 2 ^ 64
  stackBefore : 96 ≤ start.place.stackBase.toNat
  alignment : start.place.code.toNat % 4 = 0 ∧ start.place.stackBase.toNat % 16 = 0 ∧
    start.place.input.base.toNat % 8 = 0 ∧ start.place.output.base.toNat % 8 = 0 ∧
    start.place.scratch.base.toNat % 8 = 0
  continuation : (start.view.reg 1).toNat % 2 = 0 ∧
    (∀ region ∈ start.place.executable image, ¬region.contains (start.view.reg 1) 1) ∧
    (∀ i < 2, ¬Writable start.place (start.view.reg 1 + BitVec.ofNat 64 i) 1) ∧
    start.memory.canExec (start.view.reg 1) 2 = true
  inputHeader : (start.memory.read64 start.place.input.base).toNat = start.place.inputCapacity ∧
    (start.memory.read64 (start.place.input.base + 8)).toNat = start.place.offset ∧
    (start.memory.read64 (start.place.input.base + 16)).toNat = start.place.bytes.length
  outputHeader : (start.memory.read64 start.place.output.base).toNat = start.place.outputCapacity
  scratchHeader : (start.memory.read64 start.place.scratch.base).toNat = start.place.scratchCapacity
  payload : ∀ i b, start.place.bytes[i]? = some b →
    start.memory.read8 (start.place.payload.base + BitVec.ofNat 64 i) = b.toBitVec
  wrapperLoaded : ∀ row ∈ sites, LoadedSite start.memory (start.place.code + BitVec.ofNat 64 row.1) row
  crcLoaded : ∀ row ∈ Snappy.Crc32c.RISCV64.sites,
    LoadedSite start.memory (crcBase start.place.code + BitVec.ofNat 64 row.offset) row
  tableLoaded : ∀ i : Fin 256,
    start.memory.read32 (start.place.crcTable.base + BitVec.ofNat 64 (4 * i.val)) =
      (SnappyModels.Crc32c.tableWords[i.val]!).toBitVec
  wrapperTrailing : start.memory.read16 (start.place.code + 462) = 1#16
  encoderLoaded : ∀ row ∈ image.sites, LoadedSite start.memory
    (blockBase start.place.code + BitVec.ofNat 64 row.1) row
  pc : start.view.pc = start.place.code
  stackTop : start.view.reg 2 = start.place.stackAt 112
  args : start.view.reg 10 = start.place.input.base ∧ start.view.reg 11 = start.place.scratch.base ∧
    start.view.reg 12 = start.place.output.base
  registers : RegistersAgree start.machine start.view
  ram : RAMAgrees start.memory start.machine
  bare : BareMachine start.machine
  decode : DecodeProfile start.machine
  grants : Grants image start

theorem Entry.valid {start : Invocation} {image : Encoder.Image} (entry : Entry image start)
    (region : Region) (member : region ∈ start.place.executable image ++
      [start.place.input, start.place.output, start.place.scratch, start.place.fullStack, start.place.crcTable]) :
    region.valid := by
  have bound := entry.native region member
  unfold NativeExtent at bound
  change region.base.toNat + region.size ≤ 2 ^ 64
  omega

theorem Entry.source_length {start : Invocation} {image : Encoder.Image} (entry : Entry image start) :
    start.place.bytes.length < 2 ^ 56 := by
  have native := entry.native start.place.input (by simp)
  have geometry := entry.inputGeometric
  unfold NativeExtent at native
  omega

end Snappy.FrameCompress.RISCV64
