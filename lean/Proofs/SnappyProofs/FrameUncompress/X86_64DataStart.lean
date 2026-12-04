import SnappyProofs.FrameUncompress.X86_64DataBody
import SnappyProofs.FrameUncompress.X86_64DataPrelude
import SnappyProofs.FrameUncompress.X86_64ChecksumBody
import SnappyProofs.FrameUncompress.X86_64Environment

namespace Snappy.FrameUncompress.X86_64

open X86
open EthLib.Base.ByteOrder (ofLE)

def payloadChecksum (p : Placement) (body : Nat) : BitVec 32 :=
  (UInt32.ofNat (ofLE (inputPart p body 4).toArray.toVector)).toBitVec

set_option maxRecDepth 25000 in
theorem checksumWordAt {start : Invocation} (entry : Entry start) {m : Mem} (allowed : CellFrame start m)
    {offset : Nat} (fits : offset + 4 ≤ start.place.bytes.size) :
    m.readSize .d (start.place.data + BitVec.ofNat 64 offset) = (payloadChecksum start.place offset).zeroExtend 64 := by
  have observed := inputPartRead entry allowed fits (by decide)
  have norm : (inputPart start.place offset 4).length = 4 := inputPartLength fits
  have lt : ofLE (inputPart start.place offset 4).toArray.toVector < 2 ^ 32 := by
    have bound := EthLib.Base.ByteOrder.ofLE_lt (inputPart start.place offset 4).toArray.toVector
    simpa only [List.size_toArray, norm, show 256 ^ (4 : Nat) = 2 ^ 32 by decide] using bound
  apply BitVec.eq_of_toNat_eq
  change (m.readN (start.place.data + BitVec.ofNat 64 offset) 4).toNat = _
  rw [observed, payloadChecksum, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), UInt32.toNat_toBitVec]
  change ofLE (inputPart start.place offset 4).toArray.toVector =
    ofLE (inputPart start.place offset 4).toArray.toVector % 2 ^ 32
  rw [Nat.mod_eq_of_lt lt]

structure DataStartReady (start : Invocation) (s : Cpu) (chunkAt width used : Nat)
    (out : ByteArray) (tag : UInt8) : Prop where
  pc : s.rip = start.place.code + 188#64
  live : s.ms = none
  direction : s.flags.df = false
  cursor : CursorValues start s used out.size
  memory : LoopMemory start s.mem out
  tagValue : s.regs.rcx.toNat = tag.toNat
  lengthValue : s.regs.rax.toNat = width
  source : s.regs.rsi = start.place.data + BitVec.ofNat 64 chunkAt
  enough : 4 ≤ width
  inputFits : chunkAt + width ≤ start.place.bytes.size
  outputFits : out.size ≤ start.place.length
  capacity : 24 + start.place.length ≤ start.place.capacity

set_option maxRecDepth 27000 in
set_option maxHeartbeats 17000000 in
theorem replayDataStart {start : Invocation} (entry : Entry start) {s : Cpu}
    {chunkAt width used : Nat} {out : ByteArray} {tag : UInt8}
    (ready : DataStartReady start s chunkAt width used out tag) :
    ∃ final, Path start.place.code
      (dataPreludeEvents start.place (start.place.data + BitVec.ofNat 64 chunkAt)) s final ∧
      DataBodyReady start final (decide (tag.toNat = 0)) used out.size (chunkAt + 4) (width - 4) ∧
      LoopMemory start final.mem out ∧
      final.mem = s.mem.writeSize .q (start.place.frameStart + 40#64) ((payloadChecksum start.place chunkAt).zeroExtend 64) ∧
      final.mem.readSize .d (start.place.frameStart + 40#64) = (payloadChecksum start.place chunkAt).zeroExtend 64 := by
  obtain ⟨final, trace, parsed⟩ := replayDataPrelude entry ready.pc ready.live ready.memory.frame ready.cursor.stack ready.tagValue
  have fixed : SameCursor s final := by
    intro r kept
    exact parsed.keep r (by intro equal; subst r; contradiction) (by intro equal; subst r; contradiction)
      (by intro equal; subst r; contradiction) (by intro equal; subst r; contradiction)
  have readyChecksum : s.mem.readSize .d s.regs.rsi = (payloadChecksum start.place chunkAt).zeroExtend 64 := by
    rw [ready.source]
    exact checksumWordAt entry ready.memory.frame (by have := ready.enough; have := ready.inputFits; omega)
  have mem : final.mem = s.mem.writeSize .q (start.place.frameStart + 40#64)
      ((payloadChecksum start.place chunkAt).zeroExtend 64) := by rw [parsed.saved, readyChecksum]
  have fit : 24 + out.size ≤ start.place.capacity := by have := ready.outputFits; have := ready.capacity; omega
  have stable : LoopMemory.Stability start.place s.mem final.mem out := by
    rw [mem]
    exact LoopMemory.Stability.localWrite entry fit (offset := 40) (.inl (by decide)) _
  have kept := ready.memory.retain entry parsed.cells fit stable
  refine ⟨final, ?_, ⟨?_, parsed.live, trace.direction.trans ready.direction, parsed.cells, ready.cursor.keep fixed,
    ?_, ?_, ?_, ?_, ready.outputFits, ready.capacity⟩, kept, mem, ?_⟩
  · rwa [ready.source] at trace
  · by_cases zero : tag.toNat = 0 <;> simpa [zero] using parsed.pc
  · rw [parsed.pointer, ready.source, BitVec.add_assoc, BitVec.ofNat_add]
  · have fitWord : 4#64 ≤ s.regs.rax := by
      change 4 ≤ s.regs.rax.toNat
      rw [ready.lengthValue]
      exact ready.enough
    rw [parsed.width, BitVec.toNat_sub_of_le fitWord, ready.lengthValue]
    rfl
  · have fitWord : s.regs.rbp ≤ s.regs.r13 := by
      change s.regs.rbp.toNat ≤ s.regs.r13.toNat
      rw [ready.cursor.produced, ready.cursor.target]
      exact ready.outputFits
    rw [parsed.remaining, BitVec.toNat_sub_of_le fitWord, ready.cursor.target, ready.cursor.produced]
  · have short := ready.enough
    have enough := ready.inputFits
    omega
  · rw [mem, Checksum.readDwordAfterStore]

end Snappy.FrameUncompress.X86_64
