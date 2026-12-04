import SnappyProofs.FrameCompress.RISCV64Transfers
import SnappyProofs.FrameCompress.RISCV64Registers

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

namespace Snappy.FrameCompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.GetUncompressedLength.RISCV64 (retireMove byteOffsetNat)
open Snappy.ReadLength.RISCV64 (Event Region containsOffset)

def offsetCPU (start : Invocation) : CPU :=
  ((frameCPU start 9).put 5 (BitVec.ofNat 64 start.place.offset)).advance 4

def pointerCPU (start : Invocation) : CPU :=
  ((offsetCPU start).put 9 start.place.payload.base).advance 4

def countCPU (start : Invocation) : CPU :=
  ((pointerCPU start).put 18 (BitVec.ofNat 64 start.place.bytes.length)).advance 4

def scratchCPU (start : Invocation) : CPU :=
  ((countCPU start).put 19 start.place.scratch.base).advance 2

def outputCPU (start : Invocation) : CPU :=
  ((scratchCPU start).put 20 start.place.output.base).advance 2

def frontTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 20 4 [⟨.read, p.input.base + 8, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 24 4,
   Snappy.ReadLength.RISCV64.site p.code 28 4 [⟨.read, p.input.base + 16, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 32 2,
   Snappy.ReadLength.RISCV64.site p.code 34 2]

theorem inputHeaderWord {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {off : Nat} (fits : off + 8 ≤ 24) (aligned : off % 8 = 0) :
    Readable start.place (start.place.input.base + BitVec.ofNat 64 off) 8 ∧
    (start.place.input.base + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have valid := entry.valid start.place.input (by simp)
  have minSize : 24 ≤ start.place.input.size := by
    have ⟨a, _, b, c, _⟩ := entry.inputGeometric
    omega
  have h : start.place.header.valid := by
    unfold Region.valid at valid ⊢
    change start.place.input.base.toNat + 24 ≤ 2 ^ 64
    omega
  refine ⟨.inl (.inl (containsOffset h fits (by decide))), ?_⟩
  change (start.place.header.base + BitVec.ofNat 64 off).toNat % 8 = 0
  rw [byteOffsetNat h (by change off < 24; omega), Nat.add_mod, aligned]
  change (start.place.input.base.toNat % 8 + 0) % 8 = 0
  rw [entry.alignment.2.2.1]

theorem inputWord {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (cur : Cursor start) (off : Nat) (fits : off + 8 ≤ 24) :
    cur.memory.read64 (start.place.input.base + BitVec.ofNat 64 off) =
      start.memory.read64 (start.place.input.base + BitVec.ofNat 64 off) := by
  apply SnappyProofs.ARM64Memory.read64_eq_of_cells
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply cur.cells
  intro write
  have own := (entry.fixed _ write).1
  apply own
  exact containsOffset (entry.valid _ (by simp)) (by
    have geo := entry.inputGeometric
    have size : 24 ≤ start.place.input.size := by omega
    omega) (by decide)

theorem loadInputWord {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    {site : Site} {offset : Nat} (location : siteAt site.1 = some site) (marked : site.1 = offset)
    (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (base dest : Reg) (imm : BitVec 12) (off : Nat)
    (form : site.2.1.bytes.length = 4 ∧ site.2.2 = .LOAD (imm, .Regidx base, .Regidx dest, false, 8))
    (arg : cur.cpu.reg base = start.place.input.base) (extended : imm.signExtend 64 = BitVec.ofNat 64 off)
    (fits : off + 8 ≤ 24) (aligned : off % 8 = 0) :
    ∃ after : Cursor start, Retires start.place.code
      (Snappy.ReadLength.RISCV64.site start.place.code offset 4
        [⟨.read, start.place.input.base + BitVec.ofNat 64 off, 8⟩]) cur.machine after.machine ∧
      after.cpu = (cur.cpu.put dest (start.memory.read64 (start.place.input.base + BitVec.ofNat 64 off))).advance 4 ∧
      after.memory = cur.memory := by
  have atSite : cur.cpu.pc = start.place.code + BitVec.ofNat 64 site.1 := by rwa [marked]
  have address : cur.cpu.reg base + imm.signExtend 64 = start.place.input.base + BitVec.ofNat 64 off := by
    rw [arg, extended]
  obtain ⟨owned, align⟩ := inputHeaderWord entry fits aligned
  rw [← address] at owned align
  obtain ⟨after, retired, cpu, memory⟩ :=
    loadWordAt entry cur location atSite base dest imm form owned align
  have exactEvent : wrapperObserved cur.cpu site = Snappy.ReadLength.RISCV64.site start.place.code offset 4
      [⟨.read, start.place.input.base + BitVec.ofNat 64 off, 8⟩] := by
    unfold wrapperObserved Snappy.ReadLength.RISCV64.site
    rw [pc, form.1, form.2]
    change _ ++ ([⟨.read, cur.cpu.reg base + imm.signExtend 64, 8⟩] : Event) = _
    rw [address]
  refine ⟨after, exactEvent ▸ retired, ?_, memory⟩
  rw [cpu, address, inputWord entry cur off fits]

set_option linter.unusedSimpArgs false in
theorem front {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (cpu : cur.cpu = frameCPU start 9) :
    ∃ after : Cursor start, Path start.place.code (frontTrace start.place)
      cur.machine after.machine ∧ after.cpu = outputCPU start ∧ after.memory = cur.memory := by
  have input : start.view.gprs 10#5 = start.place.input.base := by
    simpa [CPU.reg] using entry.args.1
  have scratchArg : start.view.gprs 11#5 = start.place.scratch.base := by
    simpa [CPU.reg] using entry.args.2.1
  have outputArg : start.view.gprs 12#5 = start.place.output.base := by
    simpa [CPU.reg] using entry.args.2.2
  have pc20 : cur.cpu.pc = start.place.code + 20#64 := by
    simp [cpu, frameCPU, CPU.advance, CPU.put, entry.pc]
  have base0 : cur.cpu.reg 10 = start.place.input.base := by
    simp [cpu, frameCPU, CPU.advance, CPU.put, CPU.reg, input]
  obtain ⟨off, step20, offCPU, offRAM⟩ := loadInputWord entry cur (site := reviewed 20)
    rfl rfl pc20 10 5 8 8 ⟨rfl, rfl⟩ base0 rfl (by decide) (by decide)
  have offsetWord : start.memory.read64 (start.place.input.base + 8) = BitVec.ofNat 64 start.place.offset := by
    rw [← entry.inputHeader.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have offView : off.cpu = offsetCPU start := by
    rw [offCPU, cpu]
    change ((frameCPU start 9).put 5 (start.memory.read64 (start.place.input.base + 8))).advance 4 = _
    rw [offsetWord]
    rfl
  have pc24 : off.cpu.pc = start.place.code + 24#64 := by
    simp [offView, offsetCPU, frameCPU, CPU.advance, CPU.put, entry.pc, BitVec.add_assoc]
  obtain ⟨pointer, step24, pointerCPU', pointerRAM⟩ := registerAt entry off (site := reviewed 24)
    rfl rfl pc24 rfl rfl rfl (retireAddReg off.machine off.cpu off.registers 9 10 5)
  have pointerView : pointer.cpu = pointerCPU start := by
    rw [pointerCPU', offView]
    simp [pointerCPU, offsetCPU, frameCPU, CPU.advance, CPU.put, CPU.reg, input, Placement.payload]
  have pc28 : pointer.cpu.pc = start.place.code + 28#64 := by
    simp [pointerView, pointerCPU, offsetCPU, frameCPU, CPU.advance, CPU.put, entry.pc, BitVec.add_assoc]
  have base1 : pointer.cpu.reg 10 = start.place.input.base := by
    simp [pointerView, pointerCPU, offsetCPU, frameCPU, CPU.advance, CPU.put, CPU.reg, input]
  obtain ⟨count, step28, countCPU', countRAM⟩ := loadInputWord entry pointer (site := reviewed 28)
    rfl rfl pc28 10 18 16 16 ⟨rfl, rfl⟩ base1 rfl (by decide) (by decide)
  have countWord : start.memory.read64 (start.place.input.base + 16) =
      BitVec.ofNat 64 start.place.bytes.length := by
    rw [← entry.inputHeader.2.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have countView : count.cpu = countCPU start := by
    rw [countCPU', pointerView]
    change ((pointerCPU start).put 18 (start.memory.read64 (start.place.input.base + 16))).advance 4 = _
    rw [countWord]
    rfl
  have pc32 : count.cpu.pc = start.place.code + 32#64 := by
    simp [countView, countCPU, pointerCPU, offsetCPU, frameCPU, CPU.advance, CPU.put, entry.pc, BitVec.add_assoc]
  obtain ⟨scratch, step32, scratchCPU', scratchRAM⟩ := registerAt entry count (site := reviewed 32)
    rfl rfl pc32 rfl rfl rfl (retireMove count.machine count.cpu count.registers 19 11)
  have scratchView : scratch.cpu = scratchCPU start := by
    rw [scratchCPU', countView]
    simp [scratchCPU, countCPU, pointerCPU, offsetCPU, frameCPU, CPU.advance, CPU.put, CPU.reg, scratchArg]
  have pc34 : scratch.cpu.pc = start.place.code + 34#64 := by
    simp [scratchView, scratchCPU, countCPU, pointerCPU, offsetCPU, frameCPU, CPU.advance, CPU.put, entry.pc,
      BitVec.add_assoc]
  obtain ⟨out, step34, outputCPU', outputRAM⟩ := registerAt entry scratch (site := reviewed 34)
    rfl rfl pc34 rfl rfl rfl (retireMove scratch.machine scratch.cpu scratch.registers 20 12)
  have outView : out.cpu = outputCPU start := by
    rw [outputCPU', scratchView]
    simp [outputCPU, scratchCPU, countCPU, pointerCPU, offsetCPU, frameCPU, CPU.advance, CPU.put, CPU.reg, outputArg]
  exact ⟨out, .step step20 (.step step24 (.step step28 (.step step32 (.step step34 (.done _))))), outView,
    outputRAM.trans (scratchRAM.trans (countRAM.trans (pointerRAM.trans offRAM)))⟩

end Snappy.FrameCompress.RISCV64
