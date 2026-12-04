import SnappyProofs.FrameUncompress.X86_64DataGate
import SnappyProofs.FrameUncompress.X86_64ReaderSetup
import SnappyProofs.FrameUncompress.X86_64AdvanceChunk
import SnappyProofs.CompressBlock.X86_64ProbeWords

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

private def loadCRC : Instr := ⟨.mov .d (.reg .rdx) (.mem (direct .rsi)), 2⟩
private def saveCRC : Instr := ⟨.mov .q (.mem (direct .rsp 32)) (.reg .rdx), 5⟩
private def setPayloadSize : Instr := ⟨.lea .q .rdi (direct .rax (-4#64)), 4⟩
private def testTag : Instr := ⟨.bin .test .d (.reg .rcx) (.reg .rcx), 2⟩

private def testedTag (s : Cpu) : Cpu :=
  ((s.undefBit.2).setFlags
    (Flags.logic .d (Value.trunc .d s.regs.rcx) s.undefBit.1 s.flags)).setRip (s.rip + 2#64)

private theorem testedTagStep (s : Cpu) (live : s.ms = none) :
    step testTag s = testedTag s := by
  simp [testTag, testedTag, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Regs.get]

private theorem testedTagZero (s : Cpu) (tag : UInt8) (value : s.regs.rcx.toNat = tag.toNat) :
    Cc.e.eval (testedTag s).flags = decide (tag.toNat = 0) := by
  have range : s.regs.rcx.toNat < 2 ^ 32 := by
    rw [value]
    have h : tag.toNat < 256 := tag.toBitVec.isLt
    omega
  have trim := Snappy.UncompressBlock.X86_64.trunc_small .d s.regs.rcx range
  simp only [testedTag, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic,
    Flags.fromResult, Value.isZero, trim]
  have equal : s.regs.rcx = 0#64 ↔ tag.toNat = 0 :=
    ⟨fun h => value.symm.trans (congrArg BitVec.toNat h), fun h => BitVec.eq_of_toNat_eq (value.trans h)⟩
  exact Bool.eq_iff_iff.mpr (by simp [equal])

set_option maxRecDepth 25000 in
private theorem dataRows :
    CheckedRow 188 loadCRC ∧ CheckedRow 190 saveCRC ∧
    CheckedRow 195 ⟨.bin .add .q (.reg .rsi) (.imm 4), 4⟩ ∧ CheckedRow 199 setPayloadSize ∧
    CheckedRow 203 ⟨.mov .q (.reg .r8) (.reg .r13), 3⟩ ∧
    CheckedRow 206 ⟨.bin .sub .q (.reg .r8) (.reg .rbp), 3⟩ ∧ CheckedRow 209 testTag ∧
    CheckedRow 211 ⟨.jcc .e 86, 2⟩ := by decide +kernel

def dataPreludeEvents (p : Placement) (source : Val) : List (List Access) :=
  [fetchEvent p.code 188 2 ++ [⟨.read, source, 4⟩],
    fetchEvent p.code 190 5 ++ [⟨.write, p.frameStart + 40#64, 8⟩],
    fetchEvent p.code 195 4, fetchEvent p.code 199 4, fetchEvent p.code 203 3,
    fetchEvent p.code 206 3, fetchEvent p.code 209 2, fetchEvent p.code 211 2]

structure DataPreludeResult (start : Invocation) (before final : Cpu) (tag : UInt8) : Prop where
  pc : final.rip = start.place.code + (if tag.toNat = 0 then 299#64 else 213#64)
  live : final.ms = none
  cells : CellFrame start final.mem
  saved : final.mem = before.mem.writeSize .q (start.place.frameStart + 40#64)
    (before.mem.readSize .d before.regs.rsi)
  pointer : final.regs.rsi = before.regs.rsi + 4#64
  width : final.regs.rdi = before.regs.rax - 4#64
  remaining : final.regs.r8 = before.regs.r13 - before.regs.rbp
  keep : ∀ r : GPR, r ≠ .rsi → r ≠ .rdi → r ≠ .rdx → r ≠ .r8 →
    final.regs.get r = before.regs.get r

set_option maxRecDepth 25000 in
set_option maxHeartbeats 15000000 in
theorem replayDataPrelude {start : Invocation} (entry : Entry start) {s : Cpu} {tag : UInt8}
    (pc : s.rip = start.place.code + 188#64) (live : s.ms = none) (memory : CellFrame start s.mem)
    (stack : s.regs.rsp = start.place.frameStart + 8#64) (value : s.regs.rcx.toNat = tag.toNat) :
    ∃ final, Path start.place.code (dataPreludeEvents start.place s.regs.rsi) s final ∧
      DataPreludeResult start s final tag := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := dataRows
  let crc := s.mem.readSize .d s.regs.rsi
  let a := move s 2 .d .rdx crc
  let b := store a 5 .q (start.place.frameStart + 40#64) crc
  let c := addImmediate b .rsi 4 4
  let d := move c 4 .q .rdi (s.regs.rax - 4#64)
  let e := move d 3 .q .r8 s.regs.r13
  let f := subtractRegs e .r8 .rbp 3
  let g := testedTag f
  let final := g.setRip (start.place.code + BitVec.ofNat 64 (if Cc.e.eval g.flags then 299 else 211 + 2))
  have aPC : a.rip = start.place.code + 190#64 := by
    change s.rip + 2#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  have bPC : b.rip = start.place.code + 195#64 := by
    change a.rip + 5#64 = _
    rw [aPC, BitVec.add_assoc] <;> rfl
  have cPC : c.rip = start.place.code + 199#64 := by
    change b.rip + 4#64 = _
    rw [bPC, BitVec.add_assoc] <;> rfl
  have dPC : d.rip = start.place.code + 203#64 := by
    change c.rip + 4#64 = _
    rw [cPC, BitVec.add_assoc] <;> rfl
  have ePC : e.rip = start.place.code + 206#64 := by
    change d.rip + 3#64 = _
    rw [dPC, BitVec.add_assoc] <;> rfl
  have fPC : f.rip = start.place.code + 209#64 := by
    change e.rip + 3#64 = _
    rw [ePC, BitVec.add_assoc] <;> rfl
  have gPC : g.rip = start.place.code + 211#64 := by
    change f.rip + 2#64 = _
    rw [fPC, BitVec.add_assoc] <;> rfl
  have crcAddress : a.regs.rsp + 32#64 = start.place.frameStart + 40#64 := by
    change s.regs.rsp + 32#64 = _
    rw [stack, BitVec.add_assoc] <;> rfl
  have crcFit : crc.toNat < 2 ^ Size.d.bits :=
    Snappy.CompressBlock.X86_64.readN_fits s.mem s.regs.rsi 4
  have aValue : a.regs.rdx = crc := Snappy.UncompressBlock.X86_64.trunc_small .d _ crcFit
  have saved : CellFrame start b.mem := memory.store entry
    (by simp [Placement.mutable]) (size := .q) (localOwned entry (offset := 40) (by decide) (by decide)) crc
  have aStep : step loadCRC s = a := by
    have moved := loadDirect s live .d .rdx .rsi 0 2
    change step loadCRC s = move s 2 .d .rdx (s.mem.readSize .d (s.regs.rsi + 0#64)) at moved
    rwa [BitVec.add_zero] at moved
  have bStep : step saveCRC a = b := by
    have moved := storeWord a live .rsp .rdx 32 5
    change step saveCRC a = store a 5 .q (a.regs.rsp + 32#64) a.regs.rdx at moved
    rwa [crcAddress, aValue] at moved
  have dStep : step setPayloadSize c = d := by
    have cLive : c.ms = none := live
    simp [setPayloadSize, step, Cpu.stopped, cLive, direct, Ea.offset, Regs.get, d,
      move, BitVec.sub_eq_add_neg]
    rfl
  have p0 := singleRow (before := s) (after := a) entry r0 memory pc live live aStep
  have p1 := singleRow (before := a) (after := b) entry r1 memory aPC live live bStep
  have p2 := fetchOnlyRow (before := b) (after := c) entry r2 saved bPC live live
    (addImmediateStep b live .rsi 4 4) rfl
  have p3 := fetchOnlyRow (before := c) (after := d) entry r3 saved cPC live live dStep rfl
  have p4 := fetchOnlyRow (before := d) (after := e) entry r4 saved dPC live live
    (moveWord d live .r8 .r13 3) rfl
  have p5 := fetchOnlyRow (before := e) (after := f) entry r5 saved ePC live live
    (subtractRegsStep e live .r8 .rbp 3) rfl
  have p6 := fetchOnlyRow (before := f) (after := g) entry r6 saved fPC live live
    (testedTagStep f live) rfl
  have p7 := conditionalRow entry r7 gPC live saved
    (show BitVec.ofNat 64 (211 + 2) + 86 = 299#64 by decide +kernel) (by decide : 299 < 567)
  have observedLoad : instructionAccesses loadCRC loadCRC.len s =
      fetchEvent start.place.code 188 2 ++ [⟨.read, s.regs.rsi, 4⟩] := by
    simp only [loadCRC, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, directAddress, Regs.get]
    change ([⟨.fetch, s.rip, 2⟩, ⟨.read, s.regs.rsi + 0#64, 4⟩] : List Access) = _
    rw [pc, BitVec.add_zero]
    rfl
  have observedStore : instructionAccesses saveCRC saveCRC.len a =
      fetchEvent start.place.code 190 5 ++ [⟨.write, start.place.frameStart + 40#64, 8⟩] := by
    simp only [saveCRC, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, directAddress, Regs.get]
    change ([⟨.fetch, a.rip, 5⟩, ⟨.write, a.regs.rsp + 32#64, 8⟩] : List Access) = _
    rw [aPC, crcAddress]
    rfl
  rw [observedLoad] at p0
  rw [observedStore] at p1
  refine ⟨final, p0.append (p1.append (p2.append (p3.append (p4.append (p5.append (p6.append p7)))))),
    ⟨?_, live, saved, rfl, rfl, rfl, rfl, ?_⟩⟩
  · have condition := testedTagZero f tag value
    change start.place.code + BitVec.ofNat 64 (if Cc.e.eval g.flags then 299 else 211 + 2) = _
    rw [condition]
    by_cases isPacked : tag.toNat = 0 <;> simp [isPacked]
  · intro r notSource notLength notChecksum notRemaining
    cases r <;> first | contradiction | rfl

end Snappy.FrameUncompress.X86_64
