import SnappyProofs.FrameCompress.RISCV64Linear
import SnappyProofs.FrameCompress.RISCV64Front

noncomputable section

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event)

structure GateRegisters (p : Placement) (s : CPU) : Prop where
  stack : s.reg 2 = p.stackBase
  payload : s.reg 9 = p.payload.base
  count : s.reg 18 = BitVec.ofNat 64 p.bytes.length
  scratch : s.reg 19 = p.scratch.base
  output : s.reg 20 = p.output.base

theorem outputCPU_facts (start : Invocation) :
    GateRegisters start.place (outputCPU start) := by
  constructor <;> simp [outputCPU, scratchCPU, countCPU, pointerCPU, offsetCPU, frameCPU, CPU.reg, CPU.put,
    CPU.advance, Placement.stack]

theorem branch_row {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    {offset target : Nat} (x y : Reg) (immediate : BitVec 13) (op : bop)
    (found : siteAt (reviewed offset).1 = some (reviewed offset)) (siteOffset : (reviewed offset).1 = offset)
    (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (form : (reviewed offset).2.1.bytes.length = 4 ∧
      (reviewed offset).2.2 = .BTYPE (immediate, .Regidx y, .Regidx x, op))
    (targetEq : BitVec.ofNat 64 offset + immediate.signExtend 64 = BitVec.ofNat 64 target)
    (even : target % 2 = 0) :
    ∃ after : Cursor start,
      Retires start.place.code (Snappy.ReadLength.RISCV64.site start.place.code offset 4)
        cur.machine after.machine ∧
      after.cpu = {cur.cpu with pc := (start.place.code + BitVec.ofNat 64
        (if branchTaken op (cur.cpu.reg x) (cur.cpu.reg y) then target else offset + 4))} ∧
      after.memory = cur.memory := by
  have targetAddr : cur.cpu.pc + immediate.signExtend 64 = start.place.code + BitVec.ofNat 64 target := by
    rw [pc, BitVec.add_assoc, targetEq]
  have afterPC : (cur.cpu.advance 4).pc = start.place.code + BitVec.ofNat 64 (offset + 4) := by
    rw [CPU.advance, pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have place : cur.cpu.pc = start.place.code + BitVec.ofNat 64 (reviewed offset).1 := by rwa [siteOffset]
  obtain ⟨after, retired, view, mem⟩ := branchAt entry cur found place x y immediate op form
    (evenPC entry targetAddr even)
  have accessed : wrapperObserved cur.cpu (reviewed offset) = Snappy.ReadLength.RISCV64.site start.place.code offset 4 := by
    unfold wrapperObserved Snappy.ReadLength.RISCV64.site
    rw [pc, form.1, form.2]
    rfl
  refine ⟨after, accessed ▸ retired, ?_, mem⟩
  rw [view, targetAddr, afterPC]
  split <;> rfl

theorem load_cap_row {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    {offset : Nat} {address : Addr} (base dest : Reg)
    (found : siteAt (reviewed offset).1 = some (reviewed offset)) (siteOffset : (reviewed offset).1 = offset)
    (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (form : (reviewed offset).2.1.bytes.length = 4 ∧
      (reviewed offset).2.2 = .LOAD (0, .Regidx base, .Regidx dest, false, 8))
    (pointer : cur.cpu.reg base = address) (owned : Readable start.place address 8) (aligned : address.toNat % 8 = 0) :
    ∃ after : Cursor start,
      Retires start.place.code (Snappy.ReadLength.RISCV64.site start.place.code offset 4 [⟨.read, address, 8⟩])
        cur.machine after.machine ∧
      after.cpu = (cur.cpu.put dest (cur.memory.read64 address)).advance 4 ∧ after.memory = cur.memory := by
  have place : cur.cpu.pc = start.place.code + BitVec.ofNat 64 (reviewed offset).1 := by rwa [siteOffset]
  have addr : cur.cpu.reg base + (0#12).signExtend 64 = address := by
    change cur.cpu.reg base + 0#64 = address
    rw [BitVec.add_zero, pointer]
  obtain ⟨after, retired, view, mem⟩ := loadWordAt entry cur found place base dest 0 form (addr.symm ▸ owned)
    (addr.symm ▸ aligned)
  have accessed : wrapperObserved cur.cpu (reviewed offset) =
      Snappy.ReadLength.RISCV64.site start.place.code offset 4 [⟨.read, address, 8⟩] := by
    unfold wrapperObserved Snappy.ReadLength.RISCV64.site
    rw [pc, form.1, form.2]
    change _ ++ ([⟨.read, cur.cpu.reg base + (0#12).signExtend 64, 8⟩] : Event) = _
    rw [addr]
  exact ⟨after, accessed ▸ retired, view.trans (congrArg (fun a => (cur.cpu.put dest (cur.memory.read64 a)).advance 4) addr), mem⟩

end Snappy.FrameCompress.RISCV64
