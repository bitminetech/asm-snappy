import SnappyProofs.FrameUncompress.RISCV64LocalControl
import SnappyProofs.ReadLength.RISCV64Transfer

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (site afterJump afterJump_agrees afterJump_keeps run_JAL_zero)

def shortDisplacement (imm : BitVec 11) : BitVec 21 := (imm ++ 0#1).signExtend 21

private theorem retireShortJump (machine : RegisterMachine) (cpu : CPU) (registers : RegistersAgree machine cpu)
    (imm : BitVec 11) (profile : Snappy.Crc32c.RISCV64.DecodeProfile machine) (target : Addr)
    (jump : cpu.pc + (shortDisplacement imm).signExtend 64 = target) (even : Sail.BitVec.access target 0 = 0#1) :
    RegisterRetires machine 2 (.C_J imm) {cpu with pc := target} := by
  let next := (cpu.advance 2).pc
  let seed := setNextPC machine next
  have compressed : _get_Misa_C 0x800000000014112d = 1#1 := by decide +kernel
  have enabled := (SystemRegistersAgree.setNextPC machine next .misa
    (by unfold IsSystemRegister; decide +kernel)).trans profile.misaValue
  have nextPC : seed.regs.get? .nextPC = some next := by simp [seed, setNextPC]
  have atTarget : Sail.BitVec.access (cpu.pc + (shortDisplacement imm).signExtend 64) 0 = 0#1 := by rwa [jump]
  have execute := run_JAL_zero seed cpu (registers.next next) (shortDisplacement imm) next _
    nextPC atTarget enabled compressed
  rw [jump] at execute
  have newPC : (setNextPC seed target).regs.get? .nextPC = some target := by simp [setNextPC]
  have expanded : (executeSupported (.C_J imm)).run seed =
      .ok (.ExecuteAs (.JAL (shortDisplacement imm, .Regidx 0))) seed := rfl
  have ran : (retireScalar 2 (.C_J imm)).run machine = .ok true (afterJump machine cpu target) :=
    run_retireScalar_expanded _ _ _ registers 2 _ _ target expanded execute newPC
  have preserved := afterJump_keeps machine cpu target
  exact ⟨_, ran, afterJump_agrees registers target, preserved.1, preserved.2⟩

theorem jumpRow {start : Invocation} (entry : Entry start) (before : Cursor start) {offset target : Nat}
    (imm : BitVec 11) (row : AtRow offset 2 (.C_J imm))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (lands : BitVec.ofNat 64 offset + (shortDisplacement imm).signExtend 64 = BitVec.ofNat 64 target)
    (even : target % 2 = 0) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 2) before.machine after.machine ∧
      after.cpu = {before.cpu with pc := start.place.code + BitVec.ofNat 64 target} ∧ after.memory = before.memory := by
  have jump : before.cpu.pc + (shortDisplacement imm).signExtend 64 = start.place.code + BitVec.ofNat 64 target := by
    rw [pc, BitVec.add_assoc, lands]
  have checked := retireShortJump before.machine before.cpu before.registers imm (before.profile entry) _ jump (offsetEven entry even)
  exact registerRow entry before row pc checked rfl

end Snappy.FrameUncompress.RISCV64
