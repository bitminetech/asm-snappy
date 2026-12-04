import SnappyProofs.FrameUncompress.X86_64Path
import SnappyProofs.ReadLength.X86_64Contract

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Grants Region)

structure Placement where
  code : Val
  frameStart : Val
  input : Val
  data : Val
  wanted : Val
  output : Val
  consumed : Val
  bytes : ByteArray
  length : Nat
  capacity : Nat

structure Invocation where
  place : Placement
  grants : Grants
  cpu : Cpu

def Placement.wrapperCode (p : Placement) : Region := ⟨p.code, 567⟩
def Placement.readerCode (p : Placement) : Region := ⟨readerBase p.code, 79⟩
def Placement.blockCode (p : Placement) : Region := ⟨blockBase p.code, 385⟩
def Placement.crcCode (p : Placement) : Region := ⟨crcBase p.code, 68⟩
def Placement.crcTable (p : Placement) : Region :=
  ⟨p.crcCode.base + BitVec.ofNat 64 Snappy.Crc32c.X86_64.tableOffset, 1024⟩
def Placement.inputHeader (p : Placement) : Region := ⟨p.input, 24⟩
def Placement.framedBytes (p : Placement) : Region := ⟨p.data, p.bytes.size⟩
def Placement.wantedWord (p : Placement) : Region := ⟨p.wanted, 8⟩
def Placement.outputBytes (p : Placement) : Region := ⟨p.output, max 8 p.capacity⟩
def Placement.consumedWord (p : Placement) : Region := ⟨p.consumed, 8⟩
def Placement.scratch (p : Placement) : Region := ⟨p.frameStart, 112⟩
def Placement.returnSlot (p : Placement) : Region := ⟨p.frameStart + 112#64, 8⟩

def Placement.codeRegions (p : Placement) : List Region := [p.wrapperCode, p.readerCode, p.blockCode, p.crcCode]
def Placement.borrowed (p : Placement) : List Region := [p.crcTable, p.inputHeader, p.framedBytes, p.wantedWord, p.returnSlot]
def Placement.mutable (p : Placement) : List Region := [p.scratch, p.outputBytes, p.consumedWord]

def returnAddress (start : Invocation) : Val := start.cpu.mem.readSize .q start.place.returnSlot.base

structure Entry (start : Invocation) : Prop where
  codeBaseRoom : 2512 ≤ start.place.code.toNat
  mapped : ∀ area ∈ start.place.codeRegions ++ start.place.borrowed ++ start.place.mutable,
    area.base.toNat + area.size ≤ 2 ^ 47
  frameMapped : start.place.frameStart.toNat + 120 ≤ 2 ^ 47
  disjointWrites : ∀ a ∈ start.place.mutable, ∀ b ∈ start.place.codeRegions ++ start.place.borrowed, a.disjoint b
  disjointOwned : start.place.mutable.Pairwise Region.disjoint
  disjointCode : start.place.codeRegions.Pairwise Region.disjoint
  mappedCode : ∀ area ∈ start.place.codeRegions, start.grants.execute area
  readOwned : ∀ area, (∃ parent ∈ start.place.borrowed ++ start.place.mutable, parent.contains area.base area.size) →
    start.grants.read area
  writeOwned : ∀ area, (∃ parent ∈ start.place.mutable, parent.contains area.base area.size) →
    start.grants.exclusiveWrite area
  inputAligned : start.place.input.toNat % 8 = 0
  wantedAligned : start.place.wanted.toNat % 8 = 0
  outputAligned : start.place.output.toNat % 8 = 0
  consumedAligned : start.place.consumed.toNat % 8 = 0
  stackAligned : start.place.frameStart.toNat % 16 = 8
  inputArg : start.cpu.regs.rdi = start.place.input
  wantedArg : start.cpu.regs.rsi = start.place.wanted
  outputArg : start.cpu.regs.rdx = start.place.output
  consumedArg : start.cpu.regs.rcx = start.place.consumed
  stackArg : start.cpu.regs.rsp = start.place.returnSlot.base
  offsetWord : start.place.input + start.cpu.mem.readSize .q (start.place.input + 8#64) = start.place.data
  sizeWord : (start.cpu.mem.readSize .q (start.place.input + 16#64)).toNat = start.place.bytes.size
  wantedWord : (start.cpu.mem.readSize .q start.place.wanted).toNat = start.place.length
  capacityWord : (start.cpu.mem.readSize .q start.place.output).toNat = start.place.capacity
  stream : ∀ i (inRange : i < start.place.bytes.size),
    start.cpu.mem.read (start.place.data + BitVec.ofNat 64 i) = (start.place.bytes[i]'inRange).toBitVec
  wrapper : ImageLoaded start.place.code start.cpu.mem
  reader : Snappy.ReadLength.X86_64.ImageLoaded (readerBase start.place.code) start.cpu.mem
  block : Snappy.UncompressBlock.X86_64.ImageLoaded (blockBase start.place.code) start.cpu.mem
  checksum : Snappy.Crc32c.X86_64.ImageLoaded (crcBase start.place.code) start.cpu.mem
  pc : start.cpu.rip = start.place.code
  running : start.cpu.ms = none
  direction : start.cpu.flags.df = false
  returnCanonical : canonical (returnAddress start) = true
  returnOutside : ∀ area ∈ start.place.codeRegions, ¬area.contains (returnAddress start) 1

def Runs (start finish : Invocation) (steps : Nat) (trace : List (List Access)) : Prop :=
  finish = {start with cpu := finish.cpu} ∧ steps = trace.length ∧
    finish.cpu.rip = returnAddress start ∧ finish.cpu.ms = none ∧
    Path start.place.code trace start.cpu finish.cpu

end Snappy.FrameUncompress.X86_64
