import SnappyProofs.Crc32c.RISCV64Linked
import SnappyProofs.GetUncompressedLength.RISCV64Expected
import SnappyProofs.UncompressBlock.RISCV64Ownership
import SnappyReference.Block

noncomputable section

namespace Snappy.Compress.RISCV64.Encoder

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile LoadedSite Site)
open Snappy.ReadLength.RISCV64 (Access Event ReadGrant WriteGrant Region instructionFetch)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree stackImmediate)

/-- The exact linked encoder sites, including extent for Sail's last
instruction-fetch granule. The leaf proof supplies the closed recorded image. -/
abbrev Image := List Site × Nat

abbrev Image.sites (image : Image) : List Site := image.1
abbrev Image.extent (image : Image) : Nat := image.2

def Image.region (image : Image) (code : Addr) : Region := ⟨code, image.extent⟩

/-- The final aligned fetch can read two bytes from the next linked symbol. -/
def Image.pcExtent (image : Image) : Nat := image.extent - 2

def Image.pcRegion (image : Image) (code : Addr) : Region := ⟨code, image.pcExtent⟩

def dataAt (reg : Reg → Addr) (ins : instruction) : Event :=
  match ins with
  | .C_LD (imm, base, _) =>
    let .Regidx index := creg2reg_idx base
    [⟨.read, reg index + (imm.append 0#3).setWidth 64, 8⟩]
  | .C_SD (imm, base, _) =>
    let .Regidx index := creg2reg_idx base
    [⟨.write, reg index + (imm.append 0#3).setWidth 64, 8⟩]
  | .C_LDSP (slot, _) => [⟨.read, reg 2 + (stackImmediate slot).signExtend 64, 8⟩]
  | .C_SDSP (slot, _) => [⟨.write, reg 2 + (stackImmediate slot).signExtend 64, 8⟩]
  | .LOAD (offset, .Regidx base, _, _, bytes) => [⟨.read, reg base + offset.signExtend 64, bytes.toNat⟩]
  | .STORE (offset, _, .Regidx base, bytes) => [⟨.write, reg base + offset.signExtend 64, bytes.toNat⟩]
  | _ => []

def data (cpu : CPU) (ins : instruction) : Event := dataAt cpu.reg ins

def Retirement (image : Image) (code : Addr) (event : Event) (m final : RegisterMachine) : Prop :=
  ∃ (cpu : CPU) (site : Site), image.sites.find? (fun row => row.1 == site.1) = some site ∧
    RegistersAgree m cpu ∧ cpu.pc = code + BitVec.ofNat 64 site.1 ∧
    retireFetched.run m = .ok (some site.2.2) final ∧
    event = instructionFetch cpu.pc site.2.1.bytes.length ++ data cpu site.2.2

inductive Path (image : Image) (code : Addr) : List Event → RegisterMachine → RegisterMachine → Prop where
  | done (m) : Path image code [] m m
  | next {now : Event} {later : List Event} {m n final : RegisterMachine} :
      Retirement image code now m n → Path image code later n final → Path image code (now :: later) m final

structure Call where
  code : Addr
  descriptor : Addr
  cursor : Addr
  source : Addr
  target : Addr
  scratch : Addr
  input : List UInt8
  machine : RegisterMachine
  view : CPU
  memory : Memory

def Call.inputRegion (s : Call) : Region := ⟨s.source, s.input.length⟩
def Call.spanRegion (s : Call) : Region := ⟨s.descriptor, 16⟩
def Call.cursorRegion (s : Call) : Region := ⟨s.cursor, 8⟩
def Call.scratchRegion (s : Call) : Region := ⟨s.scratch, 32768⟩
def Call.stackRegion (s : Call) : Region := ⟨s.view.reg 2 - 96#64, 96⟩
def Call.targetRegion (s : Call) : Region := ⟨s.target, 3 + s.input.length + s.input.length / 6⟩

def Borrowed (s : Call) (a : Addr) (width : Nat) : Prop :=
  s.spanRegion.contains a width ∨ s.inputRegion.contains a width ∨ s.cursorRegion.contains a width

def Writable (s : Call) (a : Addr) (width : Nat) : Prop :=
  s.cursorRegion.contains a width ∨ s.scratchRegion.contains a width ∨ s.targetRegion.contains a width ∨
    s.stackRegion.contains a width

/-- Table bytes are private workspace, with read permission to access
values previously initialized by this invocation. -/
def Readable (s : Call) (a : Addr) (width : Nat) : Prop :=
  Borrowed s a width ∨ s.scratchRegion.contains a width ∨ s.stackRegion.contains a width

structure Grants (image : Image) (s : Call) : Prop where
  read : ∀ m (memory : Memory) a width, SystemRegistersAgree s.machine m →
    PermissionsAgree s.memory memory → Readable s a width →
    (width = 1 ∨ (width = 2 ∨ width = 4 ∨ width = 8) ∧ a.toNat % width = 0) → ReadGrant memory m a width
  write : ∀ m (memory : Memory) a width, SystemRegistersAgree s.machine m →
    PermissionsAgree s.memory memory → Writable s a width →
    (width = 1 ∨ (width = 2 ∨ width = 4 ∨ width = 8) ∧ a.toNat % width = 0) → WriteGrant memory m a width
  fetch : ∀ m (memory : Memory) a, SystemRegistersAgree s.machine m →
    PermissionsAgree s.memory memory → RAMAgrees memory m →
    (image.region s.code).contains a 2 → a.toNat % 2 = 0 → FetchGrants memory m a

structure Entry (image : Image) (s : Call) : Prop where
  exec : ∀ site ∈ image.sites, LoadedSite s.memory (s.code + BitVec.ofNat 64 site.1) site
  regions : ∀ region ∈ [image.region s.code, s.spanRegion, s.inputRegion, s.cursorRegion, s.scratchRegion, s.targetRegion,
    s.stackRegion], region.valid
  separate : ∀ destination ∈ [s.cursorRegion, s.scratchRegion, s.targetRegion, s.stackRegion],
    ∀ region ∈ [image.region s.code, s.spanRegion, s.inputRegion], destination.disjoint region
  cursorScratch : s.cursorRegion.disjoint s.scratchRegion
  cursorTarget : s.cursorRegion.disjoint s.targetRegion
  scratchTarget : s.scratchRegion.disjoint s.targetRegion
  stackSeparate : ∀ destination ∈ [s.cursorRegion, s.scratchRegion, s.targetRegion], s.stackRegion.disjoint destination
  stackUnderflow : 96 ≤ (s.view.reg 2).toNat
  codeAlign : s.code.toNat % 4 = 0
  scratchEnd : s.scratch.toNat + 32768 < 2 ^ 64
  scratchAlign : s.scratch.toNat % 8 = 0
  spanAlign : s.descriptor.toNat % 8 = 0
  cursorAlign : s.cursor.toNat % 8 = 0
  stackAlign : (s.view.reg 2).toNat % 16 = 0
  count : s.input.length ≤ 65536
  linkOutside : ¬(image.region s.code).contains (s.view.reg 1) 1
  linkAligned : (s.view.reg 1).toNat % 2 = 0
  pc : s.view.pc = s.code
  arguments : s.view.reg 10 = s.descriptor ∧ s.view.reg 11 = s.scratch ∧ s.view.reg 12 = s.cursor
  span : s.memory.read64 s.descriptor = s.source ∧
    (s.memory.read64 (s.descriptor + 8#64)).toNat = s.input.length
  output : s.memory.read64 s.cursor = s.target
  bytes : ∀ i b, s.input[i]? = some b →
    s.memory.read8 (s.source + BitVec.ofNat 64 i) = b.toBitVec
  registers : RegistersAgree s.machine s.view
  ram : RAMAgrees s.memory s.machine
  bare : BareMachine s.machine
  decode : DecodeProfile s.machine
  grants : Grants image s

def Preserved (r : Reg) : Prop :=
  r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ 18 ≤ r.toNat ∧ r.toNat ≤ 27

def retirementBound (n : Nat) : Nat := 30000 + 80 * n + (200 + 100 * n) * n

def Within (image : Image) (s : Call) (access : Access) : Prop :=
  match access.kind with
  | .fetch => (image.region s.code).contains access.address access.size
  | .read => Readable s access.address access.size
  | .write => Writable s access.address access.size

def Result (image : Image) (s : Call) (m : RegisterMachine) (cpu : CPU) (memory : Memory)
    (encoded : ByteArray) (trace : List Event) : Prop :=
  Path image s.code trace s.machine m ∧
  cpu.pc = s.view.reg 1 ∧ RegistersAgree m cpu ∧ RAMAgrees memory m ∧
  SystemRegistersAgree s.machine m ∧ PermissionsAgree s.memory memory ∧
  (∀ r, Preserved r → cpu.reg r = s.view.reg r) ∧ cpu.reg 10 = 0#64 ∧
  memory.read64 s.cursor = s.target + BitVec.ofNat 64 encoded.size ∧
  SnappyReference.blockElementsEncoding s.input.toByteArray encoded ∧
  encoded.size ≤ s.input.length + s.input.length / 15 + 1 ∧
  (∀ i b, encoded.toList[i]? = some b → memory.read8 (s.target + BitVec.ofNat 64 i) = b.toBitVec) ∧
  (∀ a, ¬s.cursorRegion.contains a 1 → ¬s.scratchRegion.contains a 1 →
    ¬s.stackRegion.contains a 1 → ¬(⟨s.target, encoded.size⟩ : Region).contains a 1 →
    memory.cells a = s.memory.cells a ∧ m.mem.get? a.toNat = s.machine.mem.get? a.toNat) ∧
  trace.length ≤ retirementBound s.input.length ∧
  (∀ event ∈ trace, ∀ a ∈ event, Within image s a) ∧
  OwnsEvents (fun addr => Borrowed s addr 1) [] trace

structure PublicEq (a b : Call) : Prop where
  code : a.code = b.code
  link : a.view.reg 1 = b.view.reg 1
  stack : a.view.reg 2 = b.view.reg 2
  descriptor : a.descriptor = b.descriptor
  cursor : a.cursor = b.cursor
  source : a.source = b.source
  target : a.target = b.target
  scratch : a.scratch = b.scratch
  input : a.input = b.input

/-- Typed guarantees to be instantiated by the independently audited
raw encoder. There is no assumption on prior output or table contents. -/
structure Verified (image : Image) : Prop where
  executes : ∀ s, Entry image s → ∃ m cpu memory encoded trace, Result image s m cpu memory encoded trace
  publicOutcome : ∀ left right, Entry image left → Entry image right → PublicEq left right →
    ∀ {m n cpu₁ cpu₂ mem₁ mem₂ bytes₁ bytes₂ trace₁ trace₂},
      Result image left m cpu₁ mem₁ bytes₁ trace₁ → Result image right n cpu₂ mem₂ bytes₂ trace₂ →
      trace₁ = trace₂ ∧ bytes₁ = bytes₂

end Snappy.Compress.RISCV64.Encoder
