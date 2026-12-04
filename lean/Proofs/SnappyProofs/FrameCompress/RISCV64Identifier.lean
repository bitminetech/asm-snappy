import SnappyProofs.FrameCompress.RISCV64OutputGate
import SnappyProofs.FrameCompress.RISCV64Store

noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event Region containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat)

private def idLow : List Operation :=
  [.addImm 22 20 24, .upper 5 0x50615, .addImm 5 5 (-397), .cSlli 5 32, .addImm 5 5 1791]

private theorem idLow_linked : Linear 84 idLow :=
  .step (reviewed 84) rfl rfl rfl rfl (.step (reviewed 88) rfl rfl rfl rfl
    (.step (reviewed 92) rfl rfl rfl rfl (.step (reviewed 96) rfl rfl rfl rfl
      (.step (reviewed 98) rfl rfl rfl rfl (.stop _)))))

private def idHigh : List Operation := [.cUpper 5 6, .addImm 5 5 (-1680)]

private theorem idHigh_linked : Linear 106 idHigh :=
  .step (reviewed 106) rfl rfl rfl rfl (.step (reviewed 108) rfl rfl rfl rfl (.stop _))

private def startLoop : List Operation := [.cAddImm 22 10, .cUpper 5 8, .cAddImm 5 8, .add 24 19 5, .cLi 21 0]

private theorem startLoop_linked : Linear 116 startLoop :=
  .step (reviewed 116) rfl rfl rfl rfl (.step (reviewed 118) rfl rfl rfl rfl
    (.step (reviewed 120) rfl rfl rfl rfl (.step (reviewed 122) rfl rfl rfl rfl
      (.step (reviewed 126) rfl rfl rfl rfl (.stop _)))))

def beginTrace (p : Placement) : List Event :=
  linearTrace p.code 84 idLow ++
    [Snappy.ReadLength.RISCV64.site p.code 102 4 [⟨.write, p.output.base + 24#64, 8⟩]] ++
    linearTrace p.code 106 idHigh ++
    [Snappy.ReadLength.RISCV64.site p.code 112 4 [⟨.write, p.output.base + 32#64, 2⟩]] ++
    linearTrace p.code 116 startLoop

theorem output_valid {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (enough : ProducesOutput start.place) : start.place.outputPayload.valid := by
  have mapped := entry.native start.place.output (by simp)
  have output := entry.outputGeometric
  have room := enough.2
  have lower : 24 ≤ start.place.outputCapacity := by unfold requiredCapacity at room; omega
  unfold NativeExtent at mapped
  unfold Region.valid
  change (start.place.output.base + 24#64).toNat + (start.place.outputCapacity - 24) ≤ 2 ^ 64
  rw [BitVec.toNat_add]
  change (start.place.output.base.toNat + 24) % 2 ^ 64 + (start.place.outputCapacity - 24) ≤ 2 ^ 64
  omega

theorem output_at {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (okay : ProducesOutput start.place) {offset width : Nat}
    (fits : offset + width ≤ start.place.outputCapacity - 24) (positive : 0 < width) :
    Writable start.place (start.place.outputPayload.base + BitVec.ofNat 64 offset) width :=
  .inr (.inr (.inl ⟨okay, containsOffset (output_valid entry okay) fits positive⟩))

private theorem output_room {p : Placement} (ok : ProducesOutput p) : 34 ≤ p.outputCapacity := by
  have enough := ok.2
  have idSize : EthLib.Networking.Snappy.streamIdentifier.length = 10 := rfl
  unfold requiredCapacity SnappyReference.frameBound at enough
  omega

def identifierMem (p : Placement) (memory : Memory) : Memory :=
  writeByteList
    (writeByteList memory (storeBytes (n := 8) (p.output.base + 24#64) 0x50614e73000006ff#64))
    (storeBytes (n := 2) (p.output.base + 32#64) 0x5970#16)

structure Begun (s : Invocation) (before finish : Cursor s) : Prop where
  registers : GateRegisters s.place finish.cpu
  pc : finish.cpu.pc = s.place.code + 128#64
  cursor : finish.cpu.reg 22 = s.place.output.base + 34#64
  position : finish.cpu.reg 21 = 0#64
  compressed : finish.cpu.reg 24 = s.place.scratch.base + 32776#64
  memory : finish.memory = identifierMem s.place before.memory
  kept : ∀ r : Reg, r ≠ 5#5 → r ≠ 21#5 → r ≠ 22#5 → r ≠ 24#5 → finish.cpu.reg r = before.cpu.reg r

theorem begin_frame {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc : cur.cpu.pc = start.place.code + 84#64) (ready : GateRegisters start.place cur.cpu)
    (room : ProducesOutput start.place) :
    ∃ finish : Cursor start, Path start.place.code (beginTrace start.place) cur.machine finish.machine ∧ Begun start cur finish := by
  have enough := output_room room
  obtain ⟨low, lowRun, lowView, lowMem⟩ := idLow_linked.replay entry cur pc
  have pc102 : low.cpu.pc = start.place.code + 102#64 := by
    simp only [lowView, sequence, idLow, List.foldl_cons, List.foldl_nil, Operation.apply, Operation.width,
      CPU.advance, CPU.put, pc, BitVec.add_assoc]
    rfl
  have outputReg : cur.cpu.gprs 20 = start.place.output.base := by simpa [CPU.reg] using ready.output
  have lowAddr : low.cpu.reg 22 + (0#12).signExtend 64 = start.place.output.base + 24#64 := by
    rw [lowView]
    simp (config := {decide := true}) only [sequence, idLow, List.foldl_cons, List.foldl_nil, Operation.apply,
      Operation.value, Operation.width, Operation.destination, CPU.reg, CPU.put, CPU.advance, ite_true, ite_false, outputReg]
    rw [show (0#12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    rfl
  have loAligned : (start.place.output.base + 24#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, entry.alignment.2.2.2.1]
    rfl
  have lowOwn : Writable start.place (start.place.output.base + 24#64) 8 := by
    have h := output_at entry room (offset := 0) (width := 8) (by omega) (by decide)
    change Writable start.place (start.place.outputPayload.base + 0#64) 8 at h
    rw [BitVec.add_zero] at h
    exact h
  have byteLow (i : Nat) (hi : i < 8) : Writable start.place
      (start.place.output.base + 24#64 + BitVec.ofNat 64 i) 1 :=
    output_at entry room (offset := i) (width := 1) (by omega) (by decide)
  obtain ⟨storedLow, lowWrite, lowSaved, lowBytes⟩ := storeRow entry low (site := reviewed 102) .double 22 5 0
    rfl rfl pc102 ⟨rfl,rfl⟩ lowAddr lowOwn (.inr ⟨.inr (.inr rfl), loAligned⟩) byteLow
  have pc106 : storedLow.cpu.pc = start.place.code + 106#64 := by
    rw [lowSaved]
    change low.cpu.pc + 4#64 = _
    rw [pc102, BitVec.add_assoc]
    rfl
  obtain ⟨high, highRun, highView, highMem⟩ := idHigh_linked.replay entry storedLow pc106
  have pc112 : high.cpu.pc = start.place.code + 112#64 := by
    simp only [highView, sequence, idHigh, List.foldl_cons, List.foldl_nil, Operation.apply, Operation.width,
      CPU.advance, CPU.put, pc106, BitVec.add_assoc]
    rfl
  have highAddr : high.cpu.reg 22 + (8#12).signExtend 64 = start.place.output.base + 32#64 := by
    have same : high.cpu.reg 22 = low.cpu.reg 22 := by
      rw [highView, lowSaved]
      rfl
    rw [same]
    change low.cpu.reg 22 + 0#64 = _ at lowAddr
    rw [BitVec.add_zero] at lowAddr
    rw [lowAddr, BitVec.add_assoc]
    rfl
  have hiAligned : (start.place.output.base + 32#64).toNat % 2 = 0 := by
    have aligned := entry.alignment.2.2.2.1
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod,
      ← Nat.mod_mod_of_dvd start.place.output.base.toNat (by decide : 2 ∣ 8), aligned]
    rfl
  have plus : start.place.output.base + 24#64 + 8#64 = start.place.output.base + 32#64 := by
    rw [BitVec.add_assoc]
    rfl
  have highOwn : Writable start.place (start.place.output.base + 32#64) 2 := by
    have owned := output_at entry room (offset := 8) (width := 2) (by omega) (by decide)
    change Writable start.place (start.place.output.base + 24#64 + 8#64) 2 at owned
    rwa [plus] at owned
  have byteHigh (i : Nat) (hi : i < 2) :
      Writable start.place (start.place.output.base + 32#64 + BitVec.ofNat 64 i) 1 := by
    have owned := output_at entry room (offset := 8 + i) (width := 1) (by omega) (by decide)
    change Writable start.place (start.place.output.base + 24#64 + BitVec.ofNat 64 (8 + i)) 1 at owned
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, plus] at owned
    exact owned
  obtain ⟨storedHigh, highWrite, highSaved, highBytes⟩ := storeRow entry high (site := reviewed 112) .half 22 5 8
    rfl rfl pc112 ⟨rfl,rfl⟩ highAddr highOwn (.inr ⟨.inl rfl, hiAligned⟩) byteHigh
  have pc116 : storedHigh.cpu.pc = start.place.code + 116#64 := by
    rw [highSaved]
    change high.cpu.pc + 4#64 = _
    rw [pc112, BitVec.add_assoc]
    rfl
  obtain ⟨finish, loopInit, finalView, finalMem⟩ := startLoop_linked.replay entry storedHigh pc116
  have reg (r : Reg) (a : r ≠ 5#5) (b : r ≠ 21#5) (c : r ≠ 22#5) (d : r ≠ 24#5) :
      finish.cpu.reg r = cur.cpu.reg r := by
    rw [finalView, highSaved, highView, lowSaved, lowView]
    simp [sequence, startLoop, idHigh, idLow, Operation.apply, Operation.destination, Operation.width, CPU.reg,
      CPU.advance, CPU.put, a, b, c, d]
  have size : finish.cpu.pc = start.place.code + 128#64 := by
    simp only [finalView, sequence, startLoop, List.foldl_cons, List.foldl_nil, Operation.apply, Operation.width,
      CPU.advance, CPU.put, pc116, BitVec.add_assoc]
    rfl
  have count : finish.cpu.reg 21 = 0#64 := by rw [finalView]; rfl
  have wordLow : low.cpu.reg 5 = 0x50614e73000006ff#64 := by
    rw [lowView]
    change (((0x50615#20 ++ 0#12).signExtend 64 + ((-397 : BitVec 12).signExtend 64)) <<< 32) +
      (1791#12).signExtend 64 = _
    decide +kernel
  have wordHigh : high.cpu.reg 5 = 0x5970#64 := by
    rw [highView]
    change ((6#6).signExtend 20 ++ 0#12).signExtend 64 + ((-1680 : BitVec 12).signExtend 64) = _
    decide +kernel
  have writesExact : finish.memory = identifierMem start.place cur.memory := by
    rw [finalMem, highBytes, highMem, lowBytes, lowMem, wordHigh, wordLow]
    rfl
  refine ⟨finish, (((lowRun.append (.step lowWrite (.done _))).append highRun).append
    (.step highWrite (.done _))).append loopInit, ⟨?_, size, ?_, count, ?_, writesExact, reg⟩⟩
  · exact ⟨(reg 2 (by decide) (by decide) (by decide) (by decide)).trans ready.stack,
      (reg 9 (by decide) (by decide) (by decide) (by decide)).trans ready.payload,
      (reg 18 (by decide) (by decide) (by decide) (by decide)).trans ready.count,
      (reg 19 (by decide) (by decide) (by decide) (by decide)).trans ready.scratch,
      (reg 20 (by decide) (by decide) (by decide) (by decide)).trans ready.output⟩
  · have before : storedHigh.cpu.reg 22 = low.cpu.reg 22 := by rw [highSaved, highView, lowSaved]; rfl
    rw [finalView]
    change storedHigh.cpu.reg 22 + ((10#6).signExtend 12).signExtend 64 = _
    rw [before]
    change low.cpu.reg 22 + 0#64 = _ at lowAddr
    rw [BitVec.add_zero] at lowAddr
    rw [lowAddr, BitVec.add_assoc]
    rfl
  · have before : storedHigh.cpu.reg 19 = cur.cpu.reg 19 := by rw [highSaved, highView, lowSaved, lowView]; rfl
    rw [finalView]
    change storedHigh.cpu.reg 19 + (((8#6).signExtend 20 ++ 0#12).signExtend 64 +
      ((8#6).signExtend 12).signExtend 64) = _
    have offset : (((8#6).signExtend 20 ++ 0#12).signExtend 64 + ((8#6).signExtend 12).signExtend 64) =
        32776#64 := by decide +kernel
    rw [offset, before, ready.scratch]

end Snappy.FrameCompress.RISCV64
