import SnappyProofs.UncompressBlock.RISCV64TransferLoop

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (afterJump)

def Transfer.retryDisplacement : Transfer → BitVec 11
  | .literal => -55
  | .copy => -137

private theorem retryEncoding (move : Transfer) :
    AtEncoding (move.offset + 20) 2 (.C_J move.retryDisplacement) := by
  cases move <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem retryTarget (move : Transfer) :
    BitVec.ofNat 64 (move.offset + 20) + (jumpDisplacement move.retryDisplacement).signExtend 64 = 14#64 := by
  cases move <;> decide +kernel

theorem transfer_retry_event {base : Addr} {current : CPU} (move : Transfer)
    (pc : current.pc = base + BitVec.ofNat 64 (move.offset + 20)) :
    observed current (exactSite (move.offset + 20)) = scheduled base (move.offset + 20) := by
  apply scheduled_at pc
  rw [(retryEncoding move).exact]
  rfl

theorem replay_transfer_retry {call : Invocation} {current : View} (move : Transfer)
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 (move.offset + 20)) :
    let final : View := ⟨afterJump current.machine current.registers (call.place.code + 14#64),
      { current.registers with pc := call.place.code + 14#64 }, current.memory⟩
    ScopedPath call.place [observed current.registers (exactSite (move.offset + 20))] current.machine final.machine ∧
      Live call final := by
  have target : current.registers.pc + (jumpDisplacement move.retryDisplacement).signExtend 64 =
      call.place.code + BitVec.ofNat 64 14 := by
    rw [pc, BitVec.add_assoc, retryTarget]
  have step := replay_jump move.retryDisplacement (retryEncoding move) entry live pc (evenAt entry target (by decide))
  dsimp only at step
  rw [target] at step
  exact step

end Snappy.UncompressBlock.RISCV64
