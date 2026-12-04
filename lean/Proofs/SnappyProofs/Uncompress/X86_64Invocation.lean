import SnappyProofs.Uncompress.X86_64Guard
import SnappyProofs.UncompressBlock.X86_64Entry

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Grants Region)

structure Placement where
  code : Val
  header : Region
  input : Region
  output : Val
  capacity : Nat
  frame : Val
  bytes : List UInt8
  deriving DecidableEq

def Placement.wrapperCode (place : Placement) : Region := ⟨place.code, 143⟩
def Placement.readerCode (place : Placement) : Region := ⟨readerBase place.code, 79⟩
def Placement.decoderCode (place : Placement) : Region := ⟨decoderBase place.code, 385⟩
def Placement.outputRegion (place : Placement) : Region := ⟨place.output, max 8 place.capacity⟩
def Placement.stack (place : Placement) : Region := ⟨place.frame, 56⟩
def Placement.scratch (place : Placement) : Region := ⟨place.frame, 48⟩
def Placement.slot (place : Placement) (offset : Nat) : Val := place.frame + BitVec.ofNat 64 offset
def Placement.word (place : Placement) (offset : Nat) : Region := ⟨place.slot offset, 8⟩
def Placement.span (place : Placement) (offset : Nat) : Region := ⟨place.slot offset, 16⟩

structure Invocation where
  place : Placement
  grants : Grants
  cpu : Cpu

def returnAddress (start : Invocation) : Val := start.cpu.mem.readSize .q (start.place.slot 48)

structure Entry (start : Invocation) : Prop where
  layout : Layout start.place.code
  headerValid : start.place.header.valid
  inputValid : start.place.input.valid
  outputValid : start.place.outputRegion.valid
  stackValid : start.place.stack.valid
  headerSize : 24 ≤ start.place.header.size
  inputSize : start.place.bytes.length = start.place.input.size
  inputEnd : start.place.input.base.toNat + start.place.input.size < 2 ^ 64
  outputEnd : start.place.outputRegion.base.toNat + start.place.outputRegion.size < 2 ^ 64
  stackTop : start.place.frame.toNat + 56 < 2 ^ 64
  headerAlign : start.place.header.base.toNat % 8 = 0
  outputAlign : start.place.output.toNat % 8 = 0
  stackAlign : start.place.frame.toNat % 16 = 8
  stackSeparate : ∀ area ∈ [start.place.wrapperCode, start.place.readerCode, start.place.decoderCode,
    start.place.header, start.place.input, start.place.outputRegion], start.place.stack.disjoint area
  outputSeparate : ∀ area ∈ [start.place.wrapperCode, start.place.readerCode, start.place.decoderCode,
    start.place.header, start.place.input], start.place.outputRegion.disjoint area
  mapping : ∀ area ∈ [start.place.wrapperCode, start.place.readerCode, start.place.decoderCode], start.grants.execute area
  readable : ∀ area ∈ [start.place.header, start.place.input, start.place.outputRegion, start.place.stack], start.grants.read area
  writable : start.grants.exclusiveWrite start.place.outputRegion ∧ start.grants.exclusiveWrite start.place.scratch
  readSubregion : ∀ area, start.place.stack.contains area.base area.size → start.grants.read area
  writeSubregion : ∀ area, start.place.scratch.contains area.base area.size → start.grants.exclusiveWrite area
  headerArg : start.cpu.regs.rdi = start.place.header.base
  outputArg : start.cpu.regs.rsi = start.place.output
  stackArg : start.cpu.regs.rsp = start.place.slot 48
  payloadOffset : start.place.header.base + start.cpu.mem.readSize .q (start.place.header.base + 8#64) =
    start.place.input.base
  count : (start.cpu.mem.readSize .q (start.place.header.base + 16#64)).toNat = start.place.bytes.length
  capacityWord : (start.cpu.mem.readSize .q start.place.output).toNat = start.place.capacity
  bytes : ∀ index value, start.place.bytes[index]? = some value →
    start.cpu.mem.read (start.place.input.base + BitVec.ofNat 64 index) = value.toBitVec
  wrapperImage : ImageLoaded start.place.code start.cpu.mem
  readerImage : Snappy.ReadLength.X86_64.ImageLoaded start.place.readerCode.base start.cpu.mem
  decoderImage : Snappy.UncompressBlock.X86_64.ImageLoaded start.place.decoderCode.base start.cpu.mem
  pc : start.cpu.rip = start.place.code
  running : start.cpu.ms = none
  direction : start.cpu.flags.df = false
  returnCanonical : canonical (returnAddress start) = true
  returnOutside : ¬ start.place.wrapperCode.contains (returnAddress start) 1 ∧
    ¬ start.place.readerCode.contains (returnAddress start) 1 ∧ ¬ start.place.decoderCode.contains (returnAddress start) 1

def readerState (start : Invocation) (cpu : Cpu) : Snappy.ReadLength.X86_64.CallState where
  call := ⟨start.place.readerCode.base, start.place.span 8, start.place.input, start.place.span 24,
    ⟨start.place.frame, 8⟩, start.place.bytes⟩
  grants := start.grants
  cpu := cpu

private def authority (grant : Region → Prop) (address : Val) : Prop :=
  ∃ area, grant area ∧ area.contains address 1

def decoderState (start : Invocation) (cpu : Cpu) : Snappy.UncompressBlock.X86_64.CallState where
  cpu := cpu
  grants :=
    ⟨authority start.grants.read, authority start.grants.exclusiveWrite, authority start.grants.execute⟩

def Runs (start finish : Invocation) (steps : Nat) (trace : List (List Access)) : Prop :=
  finish.place = start.place ∧ finish.grants = start.grants ∧ trace.length = steps ∧
  finish.cpu.rip = returnAddress start ∧ finish.cpu.ms = none ∧ Path start.place.code trace start.cpu finish.cpu

theorem complete_unique {s a b : Invocation} {n m : Nat} {l r : List (List Access)}
    (entry : Entry s) (left : Runs s a n l) (right : Runs s b m r) :
    a.cpu = b.cpu ∧ n = m ∧ l = r := by
  obtain ⟨_, _, lcount, lpc, _, lrun⟩ := left
  obtain ⟨_, _, rcount, rpc, _, rrun⟩ := right
  have stop : ∀ cpu : Cpu, cpu.rip = returnAddress s → linkedFetch s.place.code cpu = none := by
    intro cpu pc
    obtain ⟨outA, outB, outC⟩ := entry.returnOutside
    exact linkedFetch_outside entry.layout (pc.symm ▸ outA) (pc.symm ▸ outB) (pc.symm ▸ outC)
  obtain ⟨states, trace⟩ := lrun.unique rrun (stop _ lpc) (stop _ rpc)
  exact ⟨states, lcount.symm.trans ((congrArg List.length trace).trans rcount), trace⟩

end Snappy.Uncompress.X86_64
