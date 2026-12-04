import SnappyProofs.FrameUncompress.X86_64Rows
import SnappyProofs.FrameUncompress.X86_64HeaderValue
import SnappyProofs.GetUncompressedLength.X86_64Stack

namespace Snappy.FrameUncompress.X86_64

open X86
open EthLib.Base.ByteOrder
open Snappy.ReadLength.X86_64 (Access containsOffset)
open Snappy.GetUncompressedLength.X86_64 (readSize_writeSize_q)

private def loadHeader : Instr := ⟨.mov .d (.reg .rax) (.mem (indexed .rbx .r15)), 4⟩
private def tagHeader : Instr := ⟨.movx .zero .d .b .rcx (.reg .rax), 3⟩
private def shiftHeader : Instr := ⟨.shift .shr .d (.reg .rax) (.imm8 8), 3⟩
private def saveHeader : Instr := ⟨.mov .q (.mem (direct .rsp 48)) (.reg .rax), 5⟩

private theorem headerSites : CheckedRow 89 loadHeader ∧ CheckedRow 93 tagHeader ∧
    CheckedRow 96 shiftHeader ∧ CheckedRow 99 saveHeader := by decide +kernel

private theorem tagView (word : Val) :
    Value.trunc .d (Value.zext .b (Value.trunc .b word)) = (word.truncate 8).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (Value.trunc .d (Value.trunc .b (Value.trunc .b word))).toNat =
    ((word.setWidth 8).setWidth 64).toNat
  simp only [Snappy.UncompressBlock.X86_64.trunc_nat, Size.bits, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64),
    BitVec.toNat_setWidth]
  omega

set_option linter.unusedSimpArgs false in
private theorem projectTag (s : Cpu) (live : s.ms = none) :
    let next := step tagHeader s
    next.rip = s.rip + 3#64 ∧ next.mem = s.mem ∧ next.ms = none ∧
    next.regs = s.regs.set .rcx ((s.regs.rax.truncate 8).zeroExtend 64) := by
  simp [tagHeader, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Value.writeView, tagView]

set_option linter.unusedSimpArgs false in
private theorem projectWidth (s : Cpu) (live : s.ms = none) :
    let next := step shiftHeader s
    next.rip = s.rip + 3#64 ∧ next.mem = s.mem ∧ next.ms = none ∧
    next.regs = s.regs.set .rax ((Value.trunc .d s.regs.rax) >>> 8) := by
  have fits : Value.trunc .d ((Value.trunc .d s.regs.rax) >>> 8) = (Value.trunc .d s.regs.rax) >>> 8 := by
    apply Snappy.UncompressBlock.X86_64.trunc_small
    simp only [BitVec.toNat_ushiftRight, Snappy.UncompressBlock.X86_64.trunc_nat, Size.bits, Nat.shiftRight_eq_div_pow]
    omega
  simp [shiftHeader, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Value.writeView, Flags.shiftCount, fits]

structure HeaderAt (start : Invocation) (s : Cpu) (used : Nat) : Prop where
  pc : s.rip = start.place.code + 89#64
  live : s.ms = none
  memory : CellFrame start s.mem
  data : s.regs.rbx = start.place.data
  index : s.regs.r15 = BitVec.ofNat 64 used
  stack : s.regs.rsp = start.place.frameStart + 8#64
  fits : used + 4 ≤ start.place.bytes.size

def headerEvents (start : Invocation) (used : Nat) : List (List Access) :=
  [[⟨.fetch, start.place.code + 89#64, 4⟩, ⟨.read, start.place.data + BitVec.ofNat 64 used, 4⟩],
    [⟨.fetch, start.place.code + 93#64, 3⟩],
    [⟨.fetch, start.place.code + 96#64, 3⟩],
    [⟨.fetch, start.place.code + 99#64, 5⟩, ⟨.write, start.place.frameStart + 56#64, 8⟩]]

structure HeaderParsed (start : Invocation) (before after : Cpu) (tag : UInt8) (width : Nat) : Prop where
  pc : after.rip = start.place.code + 104#64
  live : after.ms = none
  memory : CellFrame start after.mem
  tag : after.regs.rcx.toNat = tag.toNat
  width : after.regs.rax.toNat = width
  regs : after.regs = (before.regs.set .rcx after.regs.rcx).set .rax after.regs.rax
  saved : after.mem.readSize .q (start.place.frameStart + 56#64) = after.regs.rax
  written : after.mem = before.mem.writeSize .q (start.place.frameStart + 56#64) after.regs.rax

set_option maxRecDepth 30000 in
set_option maxHeartbeats 13000000 in
theorem replayHeader {start : Invocation} (entry : Entry start) {s : Cpu} {used : Nat} (ready : HeaderAt start s used)
    {tag low middle high : UInt8} {tail : List UInt8}
    (bytes : start.place.bytes.toList.drop used = tag :: low :: middle :: high :: tail) :
    ∃ final, Path start.place.code (headerEvents start used) s final ∧
      HeaderParsed start s final tag (ofLE #v[low, middle, high]) := by
  let address := start.place.data + BitVec.ofNat 64 used
  let word := s.mem.readSize .d address
  let loaded := move s 4 .d .rax word
  let tagged := step tagHeader loaded
  let shifted := step shiftHeader tagged
  let final := store shifted 5 .q (start.place.frameStart + 56#64) shifted.regs.rax
  have src : s.regs.rbx + s.regs.r15 = address := by rw [ready.data, ready.index]
  have loadEq : step loadHeader s = loaded := by
    have effect := loadIndexed s ready.live .d .rax .rbx .r15 0 4
    change step loadHeader s = move s 4 .d .rax (s.mem.readSize .d (s.regs.rbx + s.regs.r15 + 0#64)) at effect
    rw [BitVec.add_zero, src] at effect
    exact effect
  have loadedPC : loaded.rip = start.place.code + 93#64 := by
    change s.rip + 4#64 = _
    rw [ready.pc, BitVec.add_assoc] <;> rfl
  obtain ⟨tagPC, tagMem, tagLive, tagRegs⟩ := projectTag loaded ready.live
  obtain ⟨shiftPC, shiftMem, shiftLive, shiftRegs⟩ := projectWidth tagged tagLive
  have taggedPC : tagged.rip = start.place.code + 96#64 := by rw [tagPC, loadedPC, BitVec.add_assoc] <;> rfl
  have shiftedPC : shifted.rip = start.place.code + 99#64 := by rw [shiftPC, taggedPC, BitVec.add_assoc] <;> rfl
  have shiftedStack : shifted.regs.rsp = start.place.frameStart + 8#64 := by
    rw [shiftRegs, tagRegs]
    exact ready.stack
  have slot : shifted.regs.rsp + 48#64 = start.place.frameStart + 56#64 := by
    rw [shiftedStack, BitVec.add_assoc] <;> rfl
  have saveEq : step saveHeader shifted = final := by
    have effect := storeWord shifted shiftLive .rsp .rax 48 5
    change step saveHeader shifted =
      store shifted 5 .q (shifted.regs.rsp + 48#64) shifted.regs.rax at effect
    rw [slot] at effect
    exact effect
  have shiftedMem : shifted.mem = s.mem := shiftMem.trans tagMem
  have owns : start.place.scratch ∈ start.place.mutable := by simp [Placement.mutable]
  have within := containsOffset (entry.mutableValid owns) (offset := 56) (width := 8)
    (by change 56 + 8 ≤ 112; decide) (by decide)
  have last := ready.memory.store entry owns (size := .q) within shifted.regs.rax
  have p0 := singleRow (before := s) (after := loaded) entry headerSites.1 ready.memory ready.pc ready.live ready.live loadEq
  have p1 := singleRow (before := loaded) (after := tagged) entry headerSites.2.1 ready.memory loadedPC ready.live tagLive (rfl : step tagHeader loaded = tagged)
  have p2 := singleRow (before := tagged) (after := shifted) entry headerSites.2.2.1 (tagMem.symm ▸ ready.memory) taggedPC tagLive shiftLive
    (rfl : step shiftHeader tagged = shifted)
  have p3 := singleRow (before := shifted) (after := final) entry headerSites.2.2.2 (shiftedMem.symm ▸ ready.memory) shiftedPC shiftLive shiftLive saveEq
  have e0 : instructionAccesses loadHeader loadHeader.len s = (headerEvents start used)[0]'(by change 0 < 4; decide) := by
    simp only [loadHeader, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses,
      List.append_nil, indexedAddress, Regs.get, ready.pc, src]
    change ([⟨.fetch, start.place.code + 89#64, 4⟩, ⟨.read, address + 0#64, 4⟩] : List Access) =
      [⟨.fetch, start.place.code + 89#64, 4⟩, ⟨.read, address, 4⟩]
    rw [BitVec.add_zero]
  have e1 : instructionAccesses tagHeader tagHeader.len loaded = (headerEvents start used)[1]'(by change 1 < 4; decide) := by
    change ([⟨.fetch, loaded.rip, 3⟩] : List Access) = _
    rw [loadedPC]
    rfl
  have e2 : instructionAccesses shiftHeader shiftHeader.len tagged = (headerEvents start used)[2]'(by change 2 < 4; decide) := by
    change ([⟨.fetch, tagged.rip, 3⟩] : List Access) = _
    rw [taggedPC]
    rfl
  have e3 : instructionAccesses saveHeader saveHeader.len shifted = (headerEvents start used)[3]'(by change 3 < 4; decide) := by
    simp only [saveHeader, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil,
      directAddress, Regs.get, shiftedPC]
    change ([⟨.fetch, start.place.code + 99#64, 5⟩, ⟨.write, shifted.regs.rsp + 48#64, 8⟩] : List Access) =
      [⟨.fetch, start.place.code + 99#64, 5⟩, ⟨.write, start.place.frameStart + 56#64, 8⟩]
    rw [slot]
  have numeric := headerValue entry ready.memory ready.fits bytes
  change word.toNat = _ at numeric
  have truncWord : Value.trunc .d word = word := by
    apply Snappy.UncompressBlock.X86_64.trunc_small
    have tagFits : tag.toNat < 256 := tag.toBitVec.isLt
    have tailFits := ofLE_lt #v[low, middle, high]
    change word.toNat < 2 ^ 32
    omega
  have loadedWord : loaded.regs.rax = word := truncWord
  have currentTag : shifted.regs.rcx = (word.truncate 8).zeroExtend 64 := by
    rw [shiftRegs, tagRegs]
    change (loaded.regs.rax.truncate 8).zeroExtend 64 = _
    rw [loadedWord]
  have currentWidth : shifted.regs.rax = word >>> 8 := by
    rw [shiftRegs]
    change Value.trunc .d tagged.regs.rax >>> 8 = _
    have previous : tagged.regs.rax = loaded.regs.rax := by rw [tagRegs]; rfl
    rw [previous, loadedWord]
    rw [truncWord]
  refine ⟨final, ?_, ⟨?_, shiftLive, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have path := p0.append (p1.append (p2.append p3))
    rw [e0, e1, e2, e3] at path
    exact path
  · change shifted.rip + 5#64 = _
    rw [shiftedPC, BitVec.add_assoc] <;> rfl
  · change CellFrame start (shifted.mem.writeSize .q (start.place.frameStart + 56#64) shifted.regs.rax)
    rw [shiftedMem]
    exact last
  · change shifted.regs.rcx.toNat = _
    rw [currentTag, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
    exact tagFromHeader word numeric
  · change shifted.regs.rax.toNat = _
    rw [currentWidth]
    exact chunkLengthFromHeader word numeric
  · change shifted.regs = (s.regs.set .rcx shifted.regs.rcx).set .rax shifted.regs.rax
    rw [shiftRegs, tagRegs]
    simp only [loaded, move, Cpu.setReg, Cpu.setRip, Regs.set]
  · change (shifted.mem.writeSize .q (start.place.frameStart + 56#64) shifted.regs.rax).readSize .q
      (start.place.frameStart + 56#64) = shifted.regs.rax
    exact readSize_writeSize_q _ _ _
  · change shifted.mem.writeSize .q (start.place.frameStart + 56#64) shifted.regs.rax = _
    rw [shiftedMem]
    rfl

end Snappy.FrameUncompress.X86_64
