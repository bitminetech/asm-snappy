import SnappyProofs.UncompressBlock.RISCV64Control
import SnappyProofs.UncompressBlock.RISCV64RegisterSteps
import SnappyProofs.UncompressBlock.RISCV64Schedule

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterBranch afterBranchView afterJump afterWriteView)

inductive Transfer where
  | literal
  | copy

def Transfer.offset : Transfer → Nat
  | .literal => 104
  | .copy => 268

def Transfer.source : Transfer → Reg
  | .literal => 12
  | .copy => 29

def Transfer.scratch : Transfer → Reg
  | .literal => 28
  | .copy => 30

def destinationReg : Reg := 16
def remainingReg : Reg := 6

private theorem transferEncodings (move : Transfer) :
    AtEncoding move.offset 4 (.BTYPE (20, .Regidx 0, .Regidx remainingReg, .BEQ)) ∧
    AtEncoding (move.offset + 4) 4 (.LOAD (0, .Regidx move.source, .Regidx move.scratch, true, 1)) ∧
    AtEncoding (move.offset + 8) 4 (.STORE (0, .Regidx move.scratch, .Regidx destinationReg, 1)) ∧
    AtEncoding (move.offset + 12) 2 (.C_ADDI (1, .Regidx move.source)) ∧
    AtEncoding (move.offset + 14) 2 (.C_ADDI (1, .Regidx destinationReg)) ∧
    AtEncoding (move.offset + 16) 2 (.C_ADDI (-1, .Regidx remainingReg)) ∧
    AtEncoding (move.offset + 18) 2 (.C_J (-9)) := by
  cases move <;> exact
    ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

def transferStepSchedule (base : Addr) (move : Transfer) (source target : Addr) : List Event :=
  [scheduled base move.offset,
    scheduled base (move.offset + 4) [⟨.read, source, 1⟩],
    scheduled base (move.offset + 8) [⟨.write, target, 1⟩],
    scheduled base (move.offset + 12),
    scheduled base (move.offset + 14),
    scheduled base (move.offset + 16),
    scheduled base (move.offset + 18)]

theorem transfer_guard_event {base : Addr} {current : CPU} (move : Transfer)
    (pc : current.pc = base + BitVec.ofNat 64 move.offset) :
    observed current (exactSite move.offset) = scheduled base move.offset := by
  apply scheduled_at pc
  rw [(transferEncodings move).1.exact]
  rfl

def Transfer.nextRegisters (move : Transfer) (s : CPU) (byte : BitVec 8) : CPU :=
  (((s.put move.scratch (byte.zeroExtend 64)).put move.source (s.reg move.source + 1)).put
      destinationReg (s.reg destinationReg + 1)).put remainingReg (s.reg remainingReg - 1)

private theorem fixedPC {call : Invocation} {current : View} {offset width : Nat}
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset) (dest : Reg) (value : Addr) :
    (writeView current width dest value).registers.pc = call.place.code + BitVec.ofNat 64 (offset + width) := by
  simp [writeView, afterWriteView, pc, BitVec.ofNat_add, BitVec.add_assoc]

private theorem transferEnd (move : Transfer) {call : Invocation} {current : View}
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 move.offset) :
    current.registers.pc + (20 : BitVec 13).signExtend 64 =
      call.place.code + BitVec.ofNat 64 (move.offset + 20) := by
  rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem replay_transfer_exit {call : Invocation} {current : View} (move : Transfer)
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 move.offset)
    (empty : current.registers.reg remainingReg = 0) :
    let final : View := ⟨afterBranch current.machine current.registers true 20,
      { current.registers with pc := call.place.code + BitVec.ofNat 64 (move.offset + 20) }, current.memory⟩
    ScopedPath call.place [observed current.registers (exactSite move.offset)] current.machine final.machine ∧
      Live call final := by
  have even := evenAt entry (transferEnd move pc) (by cases move <;> decide)
  have result := replay_branch remainingReg 0 20 .BEQ (transferEncodings move).1 entry live pc even
  have zero : current.registers.reg 0 = 0#64 := rfl
  have taken : branchTaken .BEQ (current.registers.reg remainingReg) (current.registers.reg 0) = true := by
    rw [empty, zero]
    rfl
  rw [taken] at result
  have finalLive := result.2
  change Live call ⟨afterBranch current.machine current.registers true 20,
    { current.registers with pc := current.registers.pc + (20 : BitVec 13).signExtend 64 }, current.memory⟩ at finalLive
  rw [transferEnd move pc] at finalLive
  exact ⟨result.1, finalLive⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 6000000 in
theorem replay_transfer_byte {call : Invocation} {current : View} (move : Transfer)
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 move.offset)
    (nonempty : current.registers.reg remainingReg ≠ 0)
    (readable : PermittedRead call.place (current.registers.reg move.source) 1)
    (writable : PermittedWrite call.place (current.registers.reg destinationReg) 1) :
    ∃ machine trace, trace.length = 7 ∧
      trace = transferStepSchedule call.place.code move
        (current.registers.reg move.source) (current.registers.reg destinationReg) ∧
      ScopedPath call.place trace current.machine machine ∧
      Live call ⟨machine, move.nextRegisters current.registers (current.memory.read8 (current.registers.reg move.source)),
        current.memory.write8 (current.registers.reg destinationReg) (current.memory.read8 (current.registers.reg move.source))⟩ := by
  let checked : View := ⟨afterBranch current.machine current.registers false 20,
    current.registers.advance 4, current.memory⟩
  have taken : branchTaken .BEQ (current.registers.reg remainingReg) (current.registers.reg 0) = false := by
    change (current.registers.reg remainingReg == current.registers.reg 0) = false
    cases compared : (current.registers.reg remainingReg == current.registers.reg 0) with
    | false => rfl
    | true => exact (nonempty (beq_iff_eq.mp compared)).elim
  have even := evenAt entry (transferEnd move pc) (by cases move <;> decide)
  have guarded := replay_branch remainingReg 0 20 .BEQ (transferEncodings move).1 entry live pc even
  rw [taken] at guarded
  have checkedLive : Live call checked := guarded.2
  have afterGuard : checked.registers.pc = call.place.code + BitVec.ofNat 64 (move.offset + 4) := by
    simp [checked, CPU.advance, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have atRead : PermittedRead call.place (checked.registers.reg move.source + (0 : BitVec 12).signExtend 64) 1 := by
    change PermittedRead call.place (current.registers.reg move.source + 0#64) 1
    rwa [BitVec.add_zero]
  have transferred := replay_load .byte move.source move.scratch 0 (transferEncodings move).2.1
    entry checkedLive afterGuard (.inl ⟨rfl, rfl⟩) atRead (.inl rfl) rfl
  let byte := current.memory.read8 (current.registers.reg move.source)
  have byteValue : Width.byte.load checked.memory (checked.registers.reg move.source + (0 : BitVec 12).signExtend 64) =
      byte.zeroExtend 64 := by
    change (current.memory.read8 (current.registers.reg move.source + 0#64)).zeroExtend 64 = _
    rw [BitVec.add_zero]
  dsimp only at transferred
  rw [byteValue] at transferred
  let loaded := writeView checked 4 move.scratch (byte.zeroExtend 64)
  have data : loaded.memory = current.memory := rfl
  have active : Live call loaded := by
    exact transferred.2
  have readPath := transferred.1
  have loadPC : loaded.registers.pc = call.place.code + BitVec.ofNat 64 (move.offset + 8) := by
    have atNext := fixedPC (width := 4) afterGuard move.scratch (byte.zeroExtend 64)
    rw [show move.offset + 4 + 4 = move.offset + 8 by omega] at atNext
    exact atNext
  have sameDest : loaded.registers.reg destinationReg = current.registers.reg destinationReg := by
    change (checked.registers.put move.scratch (byte.zeroExtend 64)).reg destinationReg = _
    rw [reg_put]
    cases move <;> rfl
  have atWrite : PermittedWrite call.place (loaded.registers.reg destinationReg + (0 : BitVec 12).signExtend 64) 1 := by
    change PermittedWrite call.place (loaded.registers.reg destinationReg + 0#64) 1
    rwa [sameDest, BitVec.add_zero]
  obtain ⟨writtenMachine, writtenPath, writtenLive⟩ := replay_store_byte destinationReg move.scratch 0
    (transferEncodings move).2.2.1 entry active loadPC atWrite
  let written : View := ⟨writtenMachine, loaded.registers.advance 4,
    current.memory.write8 (current.registers.reg destinationReg) byte⟩
  have loadedByte : (loaded.registers.reg move.scratch).setWidth 8 = byte := by
    have matching : loaded.registers.reg move.scratch = byte.zeroExtend 64 := by
      change (checked.registers.put move.scratch (byte.zeroExtend 64)).reg move.scratch = _
      rw [reg_put]
      cases move <;> rfl
    rw [matching]
    exact BitVec.eq_of_toNat_eq (by simp [BitVec.zeroExtend])
  have writtenActive : Live call written := by
    change Live call ⟨writtenMachine, loaded.registers.advance 4,
      loaded.memory.write8 (loaded.registers.reg destinationReg + 0#64) ((loaded.registers.reg move.scratch).setWidth 8)⟩ at writtenLive
    simpa [written, data, sameDest, loadedByte] using writtenLive
  have writePC : written.registers.pc = call.place.code + BitVec.ofNat 64 (move.offset + 12) := by
    simp [written, CPU.advance, loadPC, BitVec.ofNat_add, BitVec.add_assoc]
  have incrementSource := replay_addi_compressed move.source 1 (transferEncodings move).2.2.2.1 entry writtenActive writePC
  let sourceMoved := writeView written 2 move.source (written.registers.reg move.source + 1)
  have sourcePC : sourceMoved.registers.pc = call.place.code + BitVec.ofNat 64 (move.offset + 14) := by
    have atNext := fixedPC (width := 2) writePC move.source (written.registers.reg move.source + 1)
    rw [show move.offset + 12 + 2 = move.offset + 14 by omega] at atNext
    exact atNext
  have incrementDest := replay_addi_compressed destinationReg 1 (transferEncodings move).2.2.2.2.1
    entry (current := sourceMoved) incrementSource.2 sourcePC
  let destinationMoved := writeView sourceMoved 2 destinationReg (sourceMoved.registers.reg destinationReg + 1)
  have destinationPC : destinationMoved.registers.pc = call.place.code + BitVec.ofNat 64 (move.offset + 16) := by
    have atNext := fixedPC (width := 2) sourcePC destinationReg (sourceMoved.registers.reg destinationReg + 1)
    rw [show move.offset + 14 + 2 = move.offset + 16 by omega] at atNext
    exact atNext
  have decrease := replay_addi_compressed remainingReg (-1) (transferEncodings move).2.2.2.2.2.1
    entry (current := destinationMoved) incrementDest.2 destinationPC
  let counted := writeView destinationMoved 2 remainingReg (destinationMoved.registers.reg remainingReg + (-1 : Addr))
  have countedPC : counted.registers.pc = call.place.code + BitVec.ofNat 64 (move.offset + 18) := by
    have atNext := fixedPC (width := 2) destinationPC remainingReg (destinationMoved.registers.reg remainingReg + (-1 : Addr))
    rw [show move.offset + 16 + 2 = move.offset + 18 by omega] at atNext
    exact atNext
  have target : counted.registers.pc + (jumpDisplacement (-9)).signExtend 64 =
      call.place.code + BitVec.ofNat 64 move.offset := by
    rw [countedPC, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
    rw [show 18#64 + (jumpDisplacement (-9)).signExtend 64 = 0#64 by decide +kernel, BitVec.add_zero]
  have jumped := replay_jump (-9) (transferEncodings move).2.2.2.2.2.2 entry
    (current := counted) decrease.2 countedPC (evenAt entry target (by cases move <;> decide))
  let finalMachine := afterJump counted.machine counted.registers
    (counted.registers.pc + (jumpDisplacement (-9)).signExtend 64)
  refine ⟨finalMachine, _, rfl, ?_, ((((((guarded.1.append readPath).append writtenPath).append incrementSource.1).append
    incrementDest.1).append decrease.1).append jumped.1), ?_⟩
  · have loadEvent : observed checked.registers (exactSite (move.offset + 4)) =
        scheduled call.place.code (move.offset + 4) [⟨.read, current.registers.reg move.source, 1⟩] := by
      apply scheduled_at afterGuard
      rw [(transferEncodings move).2.1.exact]
      change ([⟨.read, current.registers.reg move.source + 0#64, 1⟩] : Event) = _
      rw [BitVec.add_zero]
    have storeEvent : observed loaded.registers (exactSite (move.offset + 8)) =
        scheduled call.place.code (move.offset + 8) [⟨.write, current.registers.reg destinationReg, 1⟩] := by
      apply scheduled_at loadPC
      rw [(transferEncodings move).2.2.1.exact]
      change ([⟨.write, loaded.registers.reg destinationReg + 0#64, 1⟩] : Event) = _
      rw [sameDest, BitVec.add_zero]
    have sourceEvent := scheduled_at (data := []) writePC (by rw [(transferEncodings move).2.2.2.1.exact]; rfl)
    have destEvent := scheduled_at (data := []) sourcePC (by rw [(transferEncodings move).2.2.2.2.1.exact]; rfl)
    have countEvent := scheduled_at (data := []) destinationPC (by rw [(transferEncodings move).2.2.2.2.2.1.exact]; rfl)
    have jumpEvent := scheduled_at (data := []) countedPC (by rw [(transferEncodings move).2.2.2.2.2.2.exact]; rfl)
    rw [transferStepSchedule, transfer_guard_event move pc, loadEvent, storeEvent,
      sourceEvent, destEvent, countEvent, jumpEvent]
    rfl
  · have jumpedLive := jumped.2
    let targetPC := counted.registers.pc + (jumpDisplacement (-9)).signExtend 64
    change Live call ⟨finalMachine, { counted.registers with pc := targetPC }, counted.memory⟩ at jumpedLive
    have atStart : targetPC = current.registers.pc := target.trans pc.symm
    rw [atStart] at jumpedLive
    have registers : { counted.registers with pc := current.registers.pc } = move.nextRegisters current.registers byte := by
      cases move <;> simp [counted, destinationMoved, sourceMoved, written, loaded, checked, writeView, afterWriteView,
        Transfer.nextRegisters, CPU.advance, CPU.put, CPU.reg, remainingReg, destinationReg,
        Transfer.source, Transfer.scratch, BitVec.sub_eq_add_neg]
    have liveAtTarget : Live call ⟨finalMachine, { counted.registers with pc := current.registers.pc },
        current.memory.write8 (current.registers.reg destinationReg) byte⟩ := jumpedLive
    exact (congrArg (fun view => (⟨finalMachine, view,
      current.memory.write8 (current.registers.reg destinationReg) byte⟩ : View)) registers) ▸ liveAtTarget

end Snappy.UncompressBlock.RISCV64
