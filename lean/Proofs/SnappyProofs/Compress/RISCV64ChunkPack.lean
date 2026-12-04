import SnappyProofs.Compress.RISCV64ChunkGate
import SnappyProofs.Compress.RISCV64Frame

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.GetUncompressedLength.RISCV64 (stackAddress retireAdd)
open Snappy.ReadLength.RISCV64 (Event)
open SnappyProofs.ARM64Memory

def chunkPointer (p : Placement) (processed : Nat) : Addr :=
  p.payload.base + BitVec.ofNat 64 processed

def chunkPackTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 144 4,
   Snappy.ReadLength.RISCV64.site p.code 148 2 [⟨.write, p.stackAt 88, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 150 2 [⟨.write, p.stackAt 96, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 152 2]

def packMemory (p : Placement) (processed : Nat) (memory : Memory) : Memory :=
  (memory.write64 (p.stackAt 88) (chunkPointer p processed)).write64
    (p.stackAt 96) (BitVec.ofNat 64 (chunkSize p processed))

theorem resolvedStackStore {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    {site : Site} (known : siteAt site.1 = some site) (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (slot : Fin 14) (source : Reg) (stack : cur.cpu.reg 2 = start.place.stackBase)
    (encoding : site.2.1.bytes.length = 2 ∧ site.2.2 = .C_SDSP (BitVec.ofNat 6 slot.val, .Regidx source)) :
    ∃ after : Cursor start, Encoder.Retirement wrapperImage start.place.code
      (Snappy.ReadLength.RISCV64.site start.place.code site.1 2 [⟨.write, start.place.stackAt (8 * slot.val), 8⟩])
      cur.machine after.machine ∧ after.cpu = cur.cpu.advance 2 ∧
      after.memory = cur.memory.write64 (start.place.stackAt (8 * slot.val)) (cur.cpu.reg source) := by
  obtain ⟨address, owns, alignment⟩ := frameAddress entry slot stack
  rw [← address] at owns alignment
  obtain ⟨after, retired, regs, bytes⟩ := storeStackAt entry cur known pc
    (BitVec.ofNat 6 slot.val) source encoding owns alignment
  have event : observed cur.cpu site = Snappy.ReadLength.RISCV64.site start.place.code site.1 2
      [⟨.write, start.place.stackAt (8 * slot.val), 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc, encoding.1, encoding.2]
    change _ ++ ([⟨.write, stackAddress cur.cpu (BitVec.ofNat 6 slot.val), 8⟩] : Event) = _
    rw [address]
  exact ⟨after, event ▸ retired, regs, by rwa [address] at bytes⟩

theorem chunkPack {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc144 : cur.cpu.pc = start.place.code + 144#64) (regs : SuccessRegisters start.place cur.cpu)
    (processed : Nat) (before : cur.cpu.reg 21 = BitVec.ofNat 64 processed)
    (count : cur.cpu.reg 5 = BitVec.ofNat 64 (chunkSize start.place processed)) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code (chunkPackTrace start.place)
      cur.machine after.machine ∧ after.cpu.pc = start.place.code + 154#64 ∧
      after.cpu.reg 21 = BitVec.ofNat 64 (processed + chunkSize start.place processed) ∧
      (∀ r : Reg, r ≠ 7#5 → r ≠ 21#5 → after.cpu.reg r = cur.cpu.reg r) ∧
      after.memory = packMemory start.place processed cur.memory := by
  obtain ⟨address, step144, addressCPU, addressRAM⟩ := registerAt entry cur (site := reviewed 144)
    rfl rfl pc144 rfl rfl rfl (retireAddReg cur.machine cur.cpu cur.registers 7 9 21)
  have pc148 : address.cpu.pc = start.place.code + 148#64 := by
    simp [addressCPU, CPU.advance, CPU.put, pc144, BitVec.add_assoc]
  have reg (r : Reg) (aux : r ≠ 7#5) : address.cpu.reg r = cur.cpu.reg r := by
    simp [addressCPU, CPU.advance, CPU.put, CPU.reg, aux]
  have pointer : address.cpu.reg 7#5 = chunkPointer start.place processed := by
    rw [addressCPU]
    change cur.cpu.reg 9 + cur.cpu.reg 21 = _
    rw [regs.payload, before]
    rfl
  obtain ⟨span, step148, spanCPU, spanRAM⟩ := resolvedStackStore entry address (site := reviewed 148) rfl pc148
    11 7 ((reg 2 (by decide)).trans regs.stack) ⟨rfl, rfl⟩
  have pc150 : span.cpu.pc = start.place.code + 150#64 := by
    simp [spanCPU, CPU.advance, pc148, BitVec.add_assoc]
  have stack : span.cpu.reg 2 = start.place.stackBase := by
    rw [spanCPU]
    exact (reg 2 (by decide)).trans regs.stack
  obtain ⟨descriptor, step150, descriptorCPU, descriptorRAM⟩ :=
    resolvedStackStore entry span (site := reviewed 150) rfl pc150 12 5 stack ⟨rfl, rfl⟩
  have pc152 : descriptor.cpu.pc = start.place.code + 152#64 := by
    simp [descriptorCPU, CPU.advance, pc150, BitVec.add_assoc]
  obtain ⟨after, step152, afterCPU, afterRAM⟩ := registerAt entry descriptor (site := reviewed 152)
    rfl rfl pc152 rfl rfl rfl (retireAdd descriptor.machine descriptor.cpu descriptor.registers 21 5)
  refine ⟨after, .next step144 (.next step148 (.next step150 (.next step152 (.done _)))), ?_, ?_, ?_, ?_⟩
  · simp [afterCPU, CPU.advance, CPU.put, pc152, BitVec.add_assoc]
  · rw [afterCPU, descriptorCPU, spanCPU]
    change address.cpu.reg 21#5 + address.cpu.reg 5#5 = _
    have pos : cur.cpu.reg 21#5 = BitVec.ofNat 64 processed := before
    have width : cur.cpu.reg 5#5 = BitVec.ofNat 64 (chunkSize start.place processed) := count
    have r21 : address.cpu.reg 21#5 = cur.cpu.reg 21#5 := reg 21 (by decide)
    have r5 : address.cpu.reg 5#5 = cur.cpu.reg 5#5 := reg 5 (by decide)
    rw [r21, r5, pos, width, BitVec.ofNat_add]
  · intro r aux position
    have kept : after.cpu.reg r = address.cpu.reg r := by
      simp [afterCPU, descriptorCPU, spanCPU, CPU.advance, CPU.put, CPU.reg, position]
    exact kept.trans (reg r aux)
  · rw [afterRAM, descriptorRAM, spanRAM, addressRAM]
    change (cur.memory.write64 (start.place.stackAt 88) (address.cpu.reg 7#5)).write64
      (start.place.stackAt 96) (span.cpu.reg 5#5) = _
    have take : span.cpu.reg 5#5 = cur.cpu.reg 5#5 := by rw [spanCPU]; exact reg 5 (by decide)
    have size : cur.cpu.reg 5#5 = BitVec.ofNat 64 (chunkSize start.place processed) := count
    rw [pointer, take, size]
    rfl

theorem packedWords (p : Placement) (processed : Nat) (memory : Memory) :
    (packMemory p processed memory).read64 (p.stackAt 80) = memory.read64 (p.stackAt 80) ∧
    (packMemory p processed memory).read64 (p.stackAt 88) = chunkPointer p processed ∧
    (packMemory p processed memory).read64 (p.stackAt 96) = BitVec.ofNat 64 (chunkSize p processed) := by
  unfold packMemory
  refine ⟨?_, ?_, write64_read64_same _ _ _⟩
  · change _ = memory.read64 (p.stackAt (8 * 10))
    rw [stackSlotRead p _ 10 12 _ (by decide) (by decide), ite_eq_right (by decide : (10 : Nat) ≠ 12)]
    rw [stackSlotRead p _ 10 11 _ (by decide) (by decide), ite_eq_right (by decide : (10 : Nat) ≠ 11)]
  · change _ = _
    rw [stackSlotRead p _ 11 12 _ (by decide) (by decide), ite_eq_right (by decide : (11 : Nat) ≠ 12)]
    exact write64_read64_same _ _ _

end Snappy.Compress.RISCV64
