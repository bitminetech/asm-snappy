import SnappyProofs.Baseline
import SnappyProofs.FrameCompress.X86_64Entry
import SnappyProofs.Crc32c.X86_64Trace
import SnappyProofs.CompressBlock.X86_64Machine

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.CompressBlock.X86_64 (Extent)

def checksumAccesses (event : Snappy.Crc32c.X86_64.Event) : List Access :=
  ⟨.fetch, event.fetch.address, event.fetch.width⟩ ::
    event.reads.map (fun a => ⟨.read, a.address, a.width⟩) ++
    event.writes.map (fun a => ⟨.write, a.address, a.width⟩)

def encoderAccesses : List Snappy.CompressBlock.X86_64.Access → List Access :=
  List.filterMap fun
    | .fetch address width => some ⟨.fetch, address, width⟩
    | .read address width => some ⟨.read, address, width⟩
    | .write address width => some ⟨.write, address, width⟩
    | .retire _ => none

structure Observation where
  accesses : List Access
  nextPC : Val
  deriving DecidableEq

/-- Exactly one successful retirement fetched from one of the three linked symbols. -/
inductive Retired (base : Val) : Cpu → Cpu → Observation → Prop where
  | wrapper (step : Retirement base before after events) :
      Retired base before after ⟨events, after.rip⟩
  | checksum (step : Snappy.Crc32c.X86_64.fetchedStep (crcBase base) before = some (site, after))
      (running : before.ms = none) (succeeded : after.ms = none) :
      Retired base before after ⟨checksumAccesses (Snappy.Crc32c.X86_64.observed before site), after.rip⟩
  | encoder (step : Snappy.CompressBlock.X86_64.Retirement (blockBase base) site before after) :
      Retired base before after ⟨encoderAccesses (site.observation before after), after.rip⟩

/-- The first transfer to the caller ends the invocation. -/
inductive CompleteTrace (base stop : Val) : Cpu → Cpu → Nat → List Observation → Prop where
  | returned (pc : after.rip = stop) (last : Retired base before after seen) :
      CompleteTrace base stop before after 1 [seen]
  | more (pc : mid.rip ≠ stop) (head : Retired base before mid seen)
      (tail : CompleteTrace base stop mid after count rest) :
      CompleteTrace base stop before after (count + 1) (seen :: rest)

def completed (before after : Invocation) (count : Nat) (trace : List Observation) : Prop :=
  after.place = before.place ∧ after.ram = before.ram ∧
    CompleteTrace before.place.code before.place.caller before.cpu after.cpu count trace

def capacityRefused (s : Invocation) : Prop :=
  s.place.scratchCapacity < 109272 ∨
    s.place.outputCapacity < 24 + SnappyReference.frameBound s.place.input.size

def bodySize (s : Invocation) : Nat :=
  (s.cpu.mem.readSize .q (s.place.target + 16#64)).toNat

def bodyBytes (s : Invocation) : List UInt8 :=
  List.ofFn fun i : Fin (bodySize s) =>
    UInt8.ofBitVec (s.cpu.mem.read (s.place.target + 24#64 + BitVec.ofNat 64 i.val))

def reference (before after : Invocation) : Prop :=
  after.cpu.mem.readSize .q after.place.target = before.cpu.mem.readSize .q before.place.target ∧
  ((capacityRefused before ∧ after.cpu.regs.rax = 1#64) ∨
    (¬capacityRefused before ∧ after.cpu.regs.rax = 0#64 ∧
      after.cpu.mem.readSize .q (after.place.target + 8#64) = 24#64 ∧
      24 + bodySize after ≤ before.place.outputCapacity ∧
      SnappyReference.frameEncoding before.place.input (bodyBytes after).toByteArray))

def byteOf (a : Access) (address : Val) : Prop :=
  (⟨a.address, a.width⟩ : Extent).contains address

def fetches (s : Invocation) (address : Val) : Prop :=
  ∃ r ∈ s.place.codeRegions, r.contains address

def writes (s : Invocation) (address : Val) : Prop :=
  s.place.stack.contains address ∨
    (⟨s.place.scratch, s.place.scratchCapacity⟩ : Extent).contains address ∨
    (⟨s.place.target, s.place.outputCapacity⟩ : Extent).contains address

def borrowedReads (s : Invocation) (address : Val) : Prop :=
  s.place.inputHeader.contains address ∨ s.place.payload.contains address ∨
    s.place.table.contains address ∨ s.place.returnSlot.contains address ∨
    (⟨s.place.scratch, 8⟩ : Extent).contains address ∨
    (⟨s.place.target, 8⟩ : Extent).contains address

def accessGrant (s : Invocation) (previous : List Observation) (event : Access) : Prop :=
  ∀ address, byteOf event address →
    match event.kind with
    | .fetch => fetches s address
    | .write => writes s address
    | .read => borrowedReads s address ∨ (writes s address ∧
        ∃ row ∈ previous, ∃ prior ∈ row.accesses, prior.kind = .write ∧ byteOf prior address)

def footprint (before after : Invocation) (trace : List Observation) : Prop :=
  (∀ previous row remaining, trace = previous ++ row :: remaining →
    ∀ event ∈ row.accesses, accessGrant before previous event) ∧
  (∀ address, ¬writes before address → after.cpu.mem.read address = before.cpu.mem.read address) ∧
  (capacityRefused before → ∀ address, ¬before.place.stack.contains address →
    after.cpu.mem.read address = before.cpu.mem.read address)

def abi (before after : Invocation) : Prop :=
  after.cpu.rip = before.place.caller ∧ after.cpu.regs.rsp = before.cpu.regs.rsp + 8#64 ∧
  after.cpu.ms = none ∧ after.cpu.flags.df = before.cpu.flags.df ∧
  after.cpu.regs.rbx = before.cpu.regs.rbx ∧ after.cpu.regs.rbp = before.cpu.regs.rbp ∧
  after.cpu.regs.r12 = before.cpu.regs.r12 ∧ after.cpu.regs.r13 = before.cpu.regs.r13 ∧
  after.cpu.regs.r14 = before.cpu.regs.r14 ∧ after.cpu.regs.r15 = before.cpu.regs.r15

def effects (before after : Invocation) : Prop :=
  after.ram = before.ram ∧ after.cpu.xmm = before.cpu.xmm ∧
  after.cpu.mmx = before.cpu.mmx ∧ after.cpu.mxcsr = before.cpu.mxcsr ∧
  after.cpu.fsBase = before.cpu.fsBase ∧ after.cpu.gsBase = before.cpu.gsBase

def bound (s : Invocation) : Nat :=
  64 + (192 + 32 * 65536 + (22 + 16445 + (64 * 65536 + 160) * (65536 + 1))) * s.place.input.size

/-- Match selection exposes its source. Placement contains the public source,
capacities, pointers and return link. Old workspace, output and private stack
values are unrestricted. -/
def publicEq (left right : Invocation) : Prop := left.place = right.place

/-- The loader grants remain valid through return. External writes cannot
replace executable or borrowed bytes, or overlap private writable extents. -/
def protectedEq (left right : Invocation) : Prop :=
  publicEq left right ∧ ∀ a, fetches left a → left.cpu.mem.read a = right.cpu.mem.read a

def sameOutcome (left right : Invocation) : Prop :=
  left.cpu.regs.rax = right.cpu.regs.rax ∧ left.cpu.rip = right.cpu.rip ∧
  (left.cpu.regs.rax = 0#64 → bodySize left = bodySize right ∧ bodyBytes left = bodyBytes right)

def expected : SnappyProofs.CoreContract Invocation (List Observation) where
  entry := Entry
  runs := completed
  bound := bound
  reference := reference
  footprint := footprint
  abi := abi
  effects := effects
  publicEq := publicEq
  protectedEq := protectedEq
  sameOutcome := sameOutcome

end Snappy.FrameCompress.X86_64
