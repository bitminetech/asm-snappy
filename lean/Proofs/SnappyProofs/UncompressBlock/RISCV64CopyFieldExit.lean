import SnappyProofs.UncompressBlock.RISCV64CopyLane

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterJump)

def CopyWidth.tail : CopyWidth → Nat
  | .two => 198
  | .four => 242

private theorem stepEncoding (width : CopyWidth) :
    AtEncoding width.tail 2 (.C_ADDI (BitVec.ofNat 6 width.bytes, .Regidx 12)) := by
  cases width <;> exact ⟨rfl, rfl, rfl, rfl⟩

def copyFieldExitSchedule (base : Addr) (width : CopyWidth) : List Event :=
  match width with
  | .two => [scheduled base 198, scheduled base 200]
  | .four => [scheduled base 242]

theorem replay_copy_field_exit {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced) (width : CopyWidth)
    (pc : current.registers.pc = addressAt call.place.code width.tail)
    (available : consumed + width.bytes ≤ call.place.source.size) :
    ∃ next trace, trace.length = (match width with | .two => 2 | .four => 1) ∧
      trace = copyFieldExitSchedule call.place.code width ∧ ScopedPath call.place trace current.machine next.machine ∧
      Position call next (consumed + width.bytes) produced ∧ next.registers.pc = addressAt call.place.code 244 ∧
      next.registers.reg 6 = current.registers.reg 6 ∧ next.registers.reg 28 = current.registers.reg 28 := by
  have sign : ((BitVec.ofNat 6 width.bytes).signExtend 12).signExtend 64 = BitVec.ofNat 64 width.bytes := by
    cases width <;> decide
  have advance := replay_addi_compressed 12 (BitVec.ofNat 6 width.bytes) (stepEncoding width) entry p.machine pc
  dsimp only at advance
  rw [sign] at advance
  let moved := writeView current 2 12 (current.registers.reg 12 + BitVec.ofNat 64 width.bytes)
  have live : Live call moved := advance.2
  have movedPC : moved.registers.pc = addressAt call.place.code (width.tail + 2) := by
    rw [writeView_pc, pc]
    exact address_add _ width.tail 2
  have outside (r : Reg) (notCursor : r ≠ 12) : moved.registers.reg r = current.registers.reg r :=
    writeView_other _ _ _ _ _ notCursor
  have movedPosition : Position call moved (consumed + width.bytes) produced := by
    refine ⟨live, available, p.outputBound, ?_,
      (outside 13 (by decide)).trans p.inputEnd, (outside 14 (by decide)).trans p.outputBase,
      (outside 15 (by decide)).trans p.outputEnd, (outside 16 (by decide)).trans p.output, p.initialized, ?_⟩
    · rw [writeView_dest _ _ _ _ (by decide), p.source, address_add]
    · intro r keep
      have diff : r ≠ 12 := fun same => (show ¬PreservedRegister 12 from by decide) (same ▸ keep)
      exact (outside r diff).trans (p.abi r keep)
  have stepEvent := scheduled_at (data := []) pc (by rw [(stepEncoding width).exact]; rfl)
  cases width with
  | four =>
    exact ⟨moved, _, rfl, congrArg (· :: []) stepEvent, advance.1, movedPosition, movedPC, outside 6 (by decide), outside 28 (by decide)⟩
  | two =>
    have target : moved.registers.pc + (jumpDisplacement 22).signExtend 64 = addressAt call.place.code 244 := by
      rw [movedPC]
      exact address_add _ 200 44
    have jump := replay_jump 22 (offset := 200) ⟨rfl, rfl, rfl, rfl⟩ entry live movedPC
      (evenAt entry target (by decide))
    dsimp only at jump
    rw [target] at jump
    let next : View := ⟨afterJump moved.machine moved.registers (addressAt call.place.code 244),
      { moved.registers with pc := addressAt call.place.code 244 }, moved.memory⟩
    have nextLive : Live call next := jump.2
    have nextPosition : Position call next (consumed + CopyWidth.two.bytes) produced :=
      movedPosition.same nextLive rfl (fun _ _ => rfl)
    have pc200 : moved.registers.pc = call.place.code + BitVec.ofNat 64 200 := movedPC
    have jumpEvent := scheduled_at (data := []) pc200 rfl
    refine ⟨next, _, rfl, ?_, advance.1.append jump.1, nextPosition, rfl, outside 6 (by decide),
      outside 28 (by decide)⟩
    rw [stepEvent, jumpEvent]
    rfl

end Snappy.UncompressBlock.RISCV64
