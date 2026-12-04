import SnappyProofs.FrameCompress.RISCV64GateControl

noncomputable section

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event)

theorem jumpRow {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    {offset target : Nat} (compressed : BitVec 11) (imm : BitVec 21)
    (found : siteAt (reviewed offset).1 = some (reviewed offset))
    (siteOffset : (reviewed offset).1 = offset)
    (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (form : (reviewed offset).2.1.bytes.length = 2 ∧ (reviewed offset).2.2 = .C_J compressed)
    (expands : execute_C_J compressed = .ExecuteAs (.JAL (imm, .Regidx 0)))
    (jump : BitVec.ofNat 64 offset + imm.signExtend 64 = BitVec.ofNat 64 target)
    (even : target % 2 = 0) :
    ∃ finish : Cursor start,
      Retires start.place.code (Snappy.ReadLength.RISCV64.site start.place.code offset 2) cur.machine finish.machine ∧
      finish.cpu = {cur.cpu with pc := start.place.code + BitVec.ofNat 64 target} ∧ finish.memory = cur.memory := by
  have targetAddr : cur.cpu.pc + imm.signExtend 64 = start.place.code + BitVec.ofNat 64 target := by
    rw [pc, BitVec.add_assoc, jump]
  obtain ⟨finish, retired, result, mem⟩ := registerAt entry cur found siteOffset pc form.1 form.2 rfl
    (jumpRegisters entry cur compressed imm expands (evenPC entry targetAddr even))
  exact ⟨finish, retired, by rwa [targetAddr] at result, mem⟩

end Snappy.FrameCompress.RISCV64
