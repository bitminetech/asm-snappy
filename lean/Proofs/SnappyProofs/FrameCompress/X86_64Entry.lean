import SnappyProofs.FrameCompress.X86_64Path
import SnappyProofs.CompressBlock.X86_64CallLayout
import SnappyProofs.Crc32c.X86_64Image
import SnappyReference.Frame

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Extent UserRAM)
open Snappy.ReadLength.X86_64 (Access)

structure Placement where
  code : Val
  header : Val
  source : Val
  scratch : Val
  target : Val
  entryStack : Val
  caller : Val
  scratchCapacity : Nat
  outputCapacity : Nat
  input : ByteArray

def Placement.wrapper (p : Placement) : Extent := ⟨p.code, 478⟩
def Placement.checksum (p : Placement) : Extent := ⟨crcBase p.code, 68⟩
def Placement.encoder (p : Placement) : Extent := ⟨blockBase p.code, 864⟩
def Placement.table (p : Placement) : Extent := ⟨p.code + 1048#64, 1024⟩
def Placement.inputHeader (p : Placement) : Extent := ⟨p.header, 24⟩
def Placement.payload (p : Placement) : Extent := ⟨p.source, p.input.size⟩
def Placement.workspace (p : Placement) : Extent := ⟨p.scratch, max p.scratchCapacity 8⟩
def Placement.output (p : Placement) : Extent := ⟨p.target, max p.outputCapacity 8⟩
def Placement.stack (p : Placement) : Extent := ⟨p.entryStack - 152#64, 152⟩
def Placement.returnSlot (p : Placement) : Extent := ⟨p.entryStack, 8⟩
def Placement.localBase (p : Placement) : Val := p.entryStack - 88#64

def Placement.codeRegions (p : Placement) : List Extent := [p.wrapper, p.checksum, p.encoder]
def Placement.borrowed (p : Placement) : List Extent :=
  p.codeRegions ++ [p.table, p.inputHeader, p.payload, p.returnSlot]

structure Invocation where
  place : Placement
  ram : UserRAM
  cpu : Cpu

structure Entry (s : Invocation) : Prop where
  mapped : ∀ r ∈ s.place.borrowed ++ [s.place.workspace, s.place.output, s.place.stack],
    r.base.toNat + r.width ≤ 2 ^ 47
  separatedStack : ∀ r ∈ s.place.borrowed ++ [s.place.workspace, s.place.output], s.place.stack.separate r
  separatedScratch : ∀ r ∈ s.place.borrowed ++ [s.place.output], s.place.workspace.separate r
  separatedTarget : ∀ r ∈ s.place.borrowed, s.place.output.separate r
  executable : ∀ r ∈ s.place.codeRegions, ∀ a, r.contains a → s.ram.executable a
  readable : ∀ r ∈ [s.place.table, s.place.inputHeader, s.place.payload, s.place.workspace,
      ⟨s.place.target, 8⟩, s.place.stack, s.place.returnSlot], ∀ a, r.contains a → s.ram.readable a
  writable : ∀ r ∈ [⟨s.place.scratch, s.place.scratchCapacity⟩,
      ⟨s.place.target, s.place.outputCapacity⟩, s.place.stack], ∀ a, r.contains a → s.ram.writable a
  running : s.cpu.ms = none
  pc : s.cpu.rip = s.place.code
  stack : s.cpu.regs.rsp = s.place.entryStack
  stackRoom : 152 ≤ s.place.entryStack.toNat
  stackAlign : s.place.entryStack.toNat % 16 = 8
  canonicalReturn : canonical s.place.caller = true
  outsideReturn : ∀ r ∈ s.place.codeRegions, ¬r.contains s.place.caller
  returnWord : s.cpu.mem.readSize .q s.place.entryStack = s.place.caller
  headerArg : s.cpu.regs.rdi = s.place.header
  scratchArg : s.cpu.regs.rsi = s.place.scratch
  targetArg : s.cpu.regs.rdx = s.place.target
  sourcePointer : s.place.header + s.cpu.mem.readSize .q (s.place.header + 8#64) = s.place.source
  sourceCount : (s.cpu.mem.readSize .q (s.place.header + 16#64)).toNat = s.place.input.size
  scratchWord : (s.cpu.mem.readSize .q s.place.scratch).toNat = s.place.scratchCapacity
  outputWord : (s.cpu.mem.readSize .q s.place.target).toNat = s.place.outputCapacity
  data : ∀ i b, s.place.input.toList[i]? = some b →
    s.cpu.mem.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec
  wrapperImage : ImageLoaded s.place.code s.cpu.mem
  checksumImage : Snappy.Crc32c.X86_64.ImageLoaded (crcBase s.place.code) s.cpu.mem
  encoderImage : Snappy.CompressBlock.X86_64.ImageLoaded (blockBase s.place.code) s.cpu.mem

theorem low_canonical (value : Val) (bound : value.toNat < 2 ^ 47) : canonical value = true := by
  have hi : (value >>> 47).toNat = 0 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt bound
  have zero : value >>> 47 = 0#64 := BitVec.eq_of_toNat_eq hi
  simp [canonical, zero]

theorem Entry.code_target {s : Invocation} (entry : Entry s) {region : Extent} (code : region ∈ s.place.codeRegions)
    {i : Nat} (inside : i < region.width) : canonical (region.base + BitVec.ofNat 64 i) = true := by
  apply low_canonical
  have mapped := entry.mapped region (List.mem_append_left _ (List.mem_append_left _ code))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : region.base.toNat + i < 2 ^ 64)]
  omega

theorem Entry.source_length {s : Invocation} (entry : Entry s) : s.place.input.size ≤ 2 ^ 47 := by
  have mapped := entry.mapped s.place.payload (by simp [Placement.borrowed])
  change s.place.source.toNat + s.place.input.size ≤ 2 ^ 47 at mapped
  omega

end Snappy.FrameCompress.X86_64
