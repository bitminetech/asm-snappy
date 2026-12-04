import SnappyProofs.CompressBlock.RISCV64Setup
import SnappyProofs.CompressBlock.RISCV64Stores
import SnappyProofs.CompressBlock.RISCV64Trace

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

@[simp] private theorem reg_advance (s : CPU) (width : Nat) (r : Reg) :
    (s.advance width).reg r = s.reg r := rfl

inductive LiteralLoop where
  | beforeMatch
  | suffix
  | small

def LiteralLoop.offset : LiteralLoop → Nat
  | .beforeMatch => 384
  | .suffix => 896
  | .small => 1004

private def test (loop : LiteralLoop) : Site :=
  ⟨loop.offset, .base 0x00028a63, .BTYPE (20, .Regidx 0, .Regidx 5, .BEQ)⟩
private def load (loop : LiteralLoop) : Site :=
  ⟨loop.offset + 4, .base 0x00034383, .LOAD (0, .Regidx 6, .Regidx 7, true, 1)⟩
private def store (loop : LiteralLoop) : Site :=
  ⟨loop.offset + 8, .base 0x007a8023, .STORE (0, .Regidx 7, .Regidx 21, 1)⟩
private def nextSrc (loop : LiteralLoop) : Site :=
  ⟨loop.offset + 12, .compressed 0x0305, .C_ADDI (1, .Regidx 6)⟩
private def nextDst (loop : LiteralLoop) : Site :=
  ⟨loop.offset + 14, .compressed 0x0a85, .C_ADDI (1, .Regidx 21)⟩
private def decrement (loop : LiteralLoop) : Site :=
  ⟨loop.offset + 16, .compressed 0x12fd, .C_ADDI (-1, .Regidx 5)⟩
private def repeatCopy (loop : LiteralLoop) : Site :=
  ⟨loop.offset + 18, .compressed 0xb7fd, .C_J (-9)⟩

private theorem LiteralLoop.linked (loop : LiteralLoop) :
    siteAt (test loop).offset = some (test loop) ∧
    siteAt (load loop).offset = some (load loop) ∧
    siteAt (store loop).offset = some (store loop) ∧
    siteAt (nextSrc loop).offset = some (nextSrc loop) ∧
    siteAt (nextDst loop).offset = some (nextDst loop) ∧
    siteAt (decrement loop).offset = some (decrement loop) ∧
    siteAt (repeatCopy loop).offset = some (repeatCopy loop) := by
  cases loop <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem jumpAligned {start : Call} (entry : Entry image start) (loop : LiteralLoop) :
    Sail.BitVec.access (start.code + BitVec.ofNat 64 loop.offset) 0 = 0#1 := by
  have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
  apply Snappy.ReadLength.RISCV64.pcEven_offset even
  cases loop <;> decide

private theorem jumpEnd {start : Call} (entry : Entry image start) (loop : LiteralLoop) :
    Sail.BitVec.access (start.code + BitVec.ofNat 64 (loop.offset + 20)) 0 = 0#1 := by
  have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
  apply Snappy.ReadLength.RISCV64.pcEven_offset even
  cases loop <;> decide

private theorem branchTarget (base : Addr) (loop : LiteralLoop) :
    base + BitVec.ofNat 64 loop.offset + (20 : BitVec 13).signExtend 64 =
      base + BitVec.ofNat 64 (loop.offset + 20) := by
  change base + BitVec.ofNat 64 loop.offset + BitVec.ofNat 64 20 = _
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem repeatTarget (base : Addr) (loop : LiteralLoop) :
    base + BitVec.ofNat 64 (loop.offset + 18) + (jumpImmediate (-9)).signExtend 64 =
      base + BitVec.ofNat 64 loop.offset := by
  have amount : (jumpImmediate (-9)).signExtend 64 = -18#64 := by decide +kernel
  rw [amount, BitVec.ofNat_add]
  bv_omega

private theorem nextPC (base : Addr) (offset width : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 width = base + BitVec.ofNat 64 (offset + width) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem copyExit {start : Call} (entry : Entry image start) (c : Cursor start) (loop : LiteralLoop)
    (pc : c.cpu.pc = start.code + BitVec.ofNat 64 loop.offset) (empty : c.cpu.reg 5 = 0#64) :
    ∃ after : Cursor start, Retirement image start.code (observed c.cpu (test loop)) c.machine after.machine ∧
      after.cpu = {c.cpu with pc := start.code + BitVec.ofNat 64 (loop.offset + 20)} ∧ after.memory = c.memory := by
  have align : Sail.BitVec.access (c.cpu.pc + (20 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [pc, branchTarget]
    exact jumpEnd entry loop
  obtain ⟨after, ran, cpu, memory⟩ := c.branch entry (site := test loop) loop.linked.1 pc 5 0 20 .BEQ
    ⟨rfl, rfl⟩ align
  refine ⟨after, ran, ?_, memory⟩
  rw [cpu, branchTaken, empty, reg_zero]
  rw [show (0#64 == (0 : Addr)) = true by decide]
  change {c.cpu with pc := c.cpu.pc + (20 : BitVec 13).signExtend 64} = _
  rw [pc, branchTarget]

def copyExitEvent (code : Addr) (loop : LiteralLoop) : Event :=
  Snappy.ReadLength.RISCV64.site code loop.offset 4

theorem copyExitTrace {start : Call} (entry : Entry image start) (c : Cursor start) (loop : LiteralLoop)
    (pc : c.cpu.pc = start.code + BitVec.ofNat 64 loop.offset) (empty : c.cpu.reg 5 = 0#64) :
    ∃ after : Cursor start, Retirement image start.code (copyExitEvent start.code loop) c.machine after.machine ∧
      after.cpu = {c.cpu with pc := start.code + BitVec.ofNat 64 (loop.offset + 20)} ∧ after.memory = c.memory := by
  obtain ⟨after, retired, cpu, memory⟩ := copyExit entry c loop pc empty
  have event : observed c.cpu (test loop) = copyExitEvent start.code loop := by
    unfold observed copyExitEvent Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  exact ⟨after, event ▸ retired, cpu, memory⟩

def copyByteTrace (code : Addr) (loop : LiteralLoop) (source dest : Addr) : List Event :=
  [copyExitEvent code loop,
   Snappy.ReadLength.RISCV64.site code (loop.offset + 4) 4 [⟨.read, source, 1⟩],
   Snappy.ReadLength.RISCV64.site code (loop.offset + 8) 4 [⟨.write, dest, 1⟩],
   Snappy.ReadLength.RISCV64.site code (loop.offset + 12) 2,
   Snappy.ReadLength.RISCV64.site code (loop.offset + 14) 2,
   Snappy.ReadLength.RISCV64.site code (loop.offset + 16) 2,
   Snappy.ReadLength.RISCV64.site code (loop.offset + 18) 2]

theorem ownsByteCopy (start : Call) (loop : LiteralLoop) (source dest : Addr)
    (borrowed : Borrowed start source 1) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (copyByteTrace start.code loop source dest) := by
  apply OwnsEvents.noWritesNeeded
  intro event listed op used read lane fit
  simp only [copyByteTrace, copyExitEvent, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have found := read_in_data used read
    simp only [List.mem_singleton, List.not_mem_nil] at found
  · subst op
    have zero : lane = 0 := by change lane < 1 at fit; omega
    subst lane
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using borrowed
  · subst op
    cases read

def copyByteCPU (s : CPU) (value : BitVec 8) : CPU :=
  let loaded := s.put 7 (value.zeroExtend 64)
  let source := loaded.put 6 (s.reg 6 + 1#64)
  let output := source.put 21 (s.reg 21 + 1#64)
  output.put 5 (s.reg 5 + (-1#64))

/-- One fetched byte-copy iteration. The input byte is fetched before the
output lane is written, and the actual link returns to the controlling test. -/
theorem copyByteExact {start : Call} (entry : Entry image start) (a : Cursor start) (loop : LiteralLoop)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 loop.offset) (nonzero : a.cpu.reg 5 ≠ 0#64)
    (read : Readable start (a.cpu.reg 6) 1) (write : Writable start (a.cpu.reg 21) 1) :
    ∃ after : Cursor start, Path image start.code
        (copyByteTrace start.code loop (a.cpu.reg 6) (a.cpu.reg 21)) a.machine after.machine ∧
      after.cpu = copyByteCPU a.cpu (a.memory.read8 (a.cpu.reg 6)) ∧
      after.memory = a.memory.write8 (a.cpu.reg 21) (a.memory.read8 (a.cpu.reg 6)) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := loop.linked
  have align : Sail.BitVec.access (a.cpu.pc + (20 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [pc, branchTarget]
    exact jumpEnd entry loop
  obtain ⟨b, p0, bCPU, bMem⟩ := a.branch entry (site := test loop) e0 pc 5 0 20 .BEQ
    ⟨rfl, rfl⟩ align
  have branchOff : branchTaken .BEQ (a.cpu.reg 5) (a.cpu.reg 0) = false := by
    rw [reg_zero]
    simpa [branchTaken] using nonzero
  rw [branchOff] at bCPU
  simp only [Bool.false_eq_true, ↓reduceIte] at bCPU
  have bPC : b.cpu.pc = start.code + BitVec.ofNat 64 (load loop).offset := by
    rw [bCPU, CPU.advance, pc]
    exact nextPC start.code loop.offset 4
  have bReg (r : Reg) : b.cpu.reg r = a.cpu.reg r := by rw [bCPU]; rfl
  have bAddr : b.cpu.reg 6 + (0 : BitVec 12).signExtend 64 = a.cpu.reg 6 := by
    simp [bCPU, CPU.reg]
  obtain ⟨c, p1, cCPU, cMem⟩ := b.load8 entry (site := load loop) e1 bPC 6 7 0 ⟨rfl, rfl⟩ (bAddr.symm ▸ read)
  have cPC : c.cpu.pc = start.code + BitVec.ofNat 64 (store loop).offset := by
    rw [cCPU, CPU.advance, pc_put, bPC, nextPC]
    change start.code + BitVec.ofNat 64 (loop.offset + 4 + 4) = start.code + BitVec.ofNat 64 (loop.offset + 8)
    rfl
  have cAddr : c.cpu.reg 21 + (0 : BitVec 12).signExtend 64 = a.cpu.reg 21 := by
    simp [cCPU, bReg, reg_put]
  obtain ⟨d, p2, dCPU, dMem⟩ := c.store8 entry (site := store loop) e2 cPC 21 7 0 ⟨rfl, rfl⟩ (cAddr.symm ▸ write)
  have dPC : d.cpu.pc = start.code + BitVec.ofNat 64 (nextSrc loop).offset := by
    rw [dCPU, CPU.advance, cPC, nextPC]
    rfl
  obtain ⟨e, p3, eCPU, eMem⟩ := d.regStep entry (site := nextSrc loop) e3 dPC
    (retire_C_ADDI_exact _ _ d.registers 6 1)
  have ePC : e.cpu.pc = start.code + BitVec.ofNat 64 (nextDst loop).offset := by
    rw [eCPU, CPU.advance, pc_put, dPC, nextPC]
    rfl
  obtain ⟨f, p4, fCPU, fMem⟩ := e.regStep entry (site := nextDst loop) e4 ePC
    (retire_C_ADDI_exact _ _ e.registers 21 1)
  have fPC : f.cpu.pc = start.code + BitVec.ofNat 64 (decrement loop).offset := by
    rw [fCPU, CPU.advance, pc_put, ePC, nextPC]
    rfl
  obtain ⟨g, p5, gCPU, gMem⟩ := f.regStep entry (site := decrement loop) e5 fPC
    (retire_C_ADDI_exact _ _ f.registers 5 (-1))
  have gPC : g.cpu.pc = start.code + BitVec.ofNat 64 (repeatCopy loop).offset := by
    rw [gCPU, CPU.advance, pc_put, fPC, nextPC]
    rfl
  have target : g.cpu.pc + (jumpImmediate (-9)).signExtend 64 = a.cpu.pc := by
    rw [gPC, pc]
    exact repeatTarget start.code loop
  have back : Sail.BitVec.access (g.cpu.pc + (jumpImmediate (-9)).signExtend 64) 0 = 0#1 := by
    rw [target, pc]
    exact jumpAligned entry loop
  obtain ⟨h, p6, hCPU, hMem⟩ := g.jump entry (site := repeatCopy loop) e6 gPC (-9) ⟨rfl, rfl⟩ back
  have o0 : observed a.cpu (test loop) = copyExitEvent start.code loop := by
    unfold observed copyExitEvent Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  have o1 : observed b.cpu (load loop) = Snappy.ReadLength.RISCV64.site start.code (loop.offset + 4) 4
      [⟨.read, a.cpu.reg 6, 1⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch b.cpu.pc 4 ++
      [⟨.read, b.cpu.reg 6 + (0 : BitVec 12).signExtend 64, 1⟩] = _
    rw [bPC, bAddr]
    rfl
  have o2 : observed c.cpu (store loop) = Snappy.ReadLength.RISCV64.site start.code (loop.offset + 8) 4
      [⟨.write, a.cpu.reg 21, 1⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch c.cpu.pc 4 ++
      [⟨.write, c.cpu.reg 21 + (0 : BitVec 12).signExtend 64, 1⟩] = _
    rw [cPC, cAddr]
    rfl
  have o3 : observed d.cpu (nextSrc loop) = Snappy.ReadLength.RISCV64.site start.code (loop.offset + 12) 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [dPC]
    rfl
  have o4 : observed e.cpu (nextDst loop) = Snappy.ReadLength.RISCV64.site start.code (loop.offset + 14) 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [ePC]
    rfl
  have o5 : observed f.cpu (decrement loop) = Snappy.ReadLength.RISCV64.site start.code (loop.offset + 16) 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [fPC]
    rfl
  have o6 : observed g.cpu (repeatCopy loop) = Snappy.ReadLength.RISCV64.site start.code (loop.offset + 18) 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [gPC]
    rfl
  refine ⟨h, .next (o0 ▸ p0) (.next (o1 ▸ p1) (.next (o2 ▸ p2) (.next (o3 ▸ p3) (.next (o4 ▸ p4)
    (.next (o5 ▸ p5) (.next (o6 ▸ p6) (.done _))))))), ?_, ?_⟩
  · have loadedCPU := cCPU
    rw [bAddr, bMem] at loadedCPU
    rw [hCPU, target]
    simp [copyByteCPU, gCPU, fCPU, eCPU, dCPU, loadedCPU, bCPU, CPU.advance, CPU.put, CPU.reg]
  · rw [hMem, gMem, fMem, eMem, dMem, cAddr, cMem, bMem]
    have byte : (c.cpu.reg 7).setWidth 8 = a.memory.read8 (a.cpu.reg 6) := by
      rw [cCPU, reg_advance, reg_put, bAddr, bMem]
      simp
    rw [byte]

theorem copyByte {start : Call} (entry : Entry image start) (a : Cursor start) (loop : LiteralLoop)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 loop.offset) (nonzero : a.cpu.reg 5 ≠ 0#64)
    (read : Readable start (a.cpu.reg 6) 1) (write : Writable start (a.cpu.reg 21) 1) :
    ∃ after : Cursor start, ∃ events, Path image start.code events a.machine after.machine ∧ events.length = 7 ∧
      after.cpu = copyByteCPU a.cpu (a.memory.read8 (a.cpu.reg 6)) ∧
      after.memory = a.memory.write8 (a.cpu.reg 21) (a.memory.read8 (a.cpu.reg 6)) := by
  obtain ⟨after, ran, cpu, memory⟩ := copyByteExact entry a loop pc nonzero read write
  exact ⟨after, _, ran, rfl, cpu, memory⟩

end Snappy.CompressBlock.RISCV64
