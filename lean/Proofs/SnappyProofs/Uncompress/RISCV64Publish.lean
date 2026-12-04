import SnappyProofs.Uncompress.RISCV64AfterDecoder
import SnappyProofs.ReadLength.RISCV64Transfer

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat)
open Snappy.ReadLength.RISCV64 (Event containsOffset afterJump afterJump_agrees afterJump_keeps run_JAL_zero)

def publishTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 100 2 [⟨.read, p.stackAt 104, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 102 2,
   Snappy.ReadLength.RISCV64.site p.code 104 4 [⟨.write, p.output + 8#64, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 108 4 [⟨.write, p.output + 16#64, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 112 2,
   Snappy.ReadLength.RISCV64.site p.code 114 2]

def publishedMemory (p : Placement) (memory : Memory) (n : Nat) : Memory :=
  (memory.write64 (p.output + 8#64) 24#64).write64 (p.output + 16#64) (BitVec.ofNat 64 n)

private theorem outWord {start : Invocation} (entry : Entry start) (fit : 24 ≤ start.place.capacity)
    (off : Nat) (inEnvelope : off + 8 ≤ 24) (aligned : off % 8 = 0) :
    Writable start.place (start.place.output + BitVec.ofNat 64 off) 8 ∧
      (start.place.output + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have cap : 24 ≤ start.place.outputRegion.size := Nat.le_trans fit (Nat.le_max_left _ _)
  have room := containsOffset entry.outputValid (offset := off) (width := 8) (by omega) (by decide)
  refine ⟨.inr room, ?_⟩
  change (start.place.outputRegion.base + BitVec.ofNat 64 off).toNat % 8 = 0
  rw [byteOffsetNat entry.outputValid (by omega), Nat.add_mod]
  change (start.place.output.toNat % 8 + off % 8) % 8 = 0
  rw [entry.outputAlign, aligned]

private theorem skipRefusal {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (pc : cursor.cpu.pc = start.place.code + 114#64) :
    RegisterRetires cursor.machine 2 (.C_J 2)
      { cursor.cpu with pc := start.place.code + 118#64 } := by
  let next := cursor.cpu.pc + BitVec.ofNat 64 2
  let target := cursor.cpu.pc + (4 : BitVec 21).signExtend 64
  have targetPC : target = start.place.code + 118#64 := by
    dsimp only [target]
    rw [pc, BitVec.add_assoc]
    rfl
  let prepare := setNextPC cursor.machine next
  have profile := cursorProfile entry cursor
  have enabled := (SystemRegistersAgree.setNextPC cursor.machine next .misa
    (by unfold IsSystemRegister; decide +kernel)).trans profile.misaValue
  have nextPC : prepare.regs.get? .nextPC = some next := by simp [prepare, setNextPC]
  have execute := run_JAL_zero prepare cursor.cpu (cursor.registers.next next)
    4 next _ nextPC (evenPC entry targetPC (by decide)) enabled (by decide +kernel)
  have newPC : (setNextPC prepare target).regs.get? .nextPC = some target := by simp [setNextPC]
  have expand : (executeSupported (.C_J 2)).run prepare =
      .ok (.ExecuteAs (.JAL (4, .Regidx 0))) prepare := rfl
  have ran : (retireScalar 2 (.C_J 2)).run cursor.machine =
      .ok true (afterJump cursor.machine cursor.cpu target) :=
    run_retireScalar_expanded _ _ _ cursor.registers 2 _ _ target expand execute newPC
  have keeps := afterJump_keeps cursor.machine cursor.cpu target
  have agree := afterJump_agrees cursor.registers target
  rw [targetPC] at agree
  rw [← targetPC]
  exact ⟨_, ran, afterJump_agrees cursor.registers target, keeps.1, keeps.2⟩

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
theorem publishOutput {start : Invocation} (entry : Entry start) (cursor : Cursor start) (n : Nat)
    (pc : cursor.cpu.pc = start.place.code + 100#64) (sp : cursor.cpu.reg 2#5 = start.place.stack.base)
    (out : cursor.cpu.reg 9#5 = start.place.output) (declared : cursor.memory.read64 (start.place.stackAt 104) = BitVec.ofNat 64 n)
    (fit : 24 ≤ start.place.capacity) :
    ∃ after : Cursor start, Path start.place.code (publishTrace start.place) cursor.machine after.machine ∧
      after.cpu.pc = start.place.code + 118#64 ∧ after.cpu.reg 10#5 = 0#64 ∧ after.cpu.reg 2#5 = start.place.stack.base ∧
      after.memory = publishedMemory start.place cursor.memory n := by
  obtain ⟨value, e100, c100, m100⟩ := loadStackAt entry cursor (site := reviewed 100) rfl pc
    ⟨13, by decide⟩ 5 sp ⟨rfl, rfl⟩ (by decide)
  have pc102 : value.cpu.pc = start.place.code + 102#64 := by
    simp [c100, CPU.advance, pc_put, pc, BitVec.add_assoc]
  obtain ⟨constant, e102, c102, m102⟩ := advanceRegister entry value (site := reviewed 102) rfl pc102
    (retireLI value.machine value.cpu value.registers 6 24) (keepsWrite value.cpu 6 _ (by decide))
  have pc104 : constant.cpu.pc = start.place.code + 104#64 := by
    simp [c102, CPU.advance, pc_put, pc102, BitVec.add_assoc]
  have ptr104 : constant.cpu.reg 9#5 = start.place.output := by simp [c102, c100, reg_put, out]
  have dest104 : constant.cpu.reg 9 + (8 : BitVec 12).signExtend 64 = start.place.output + 8#64 :=
    congrArg (· + 8#64) ptr104
  obtain ⟨own104, align104⟩ := outWord entry fit 8 (by decide) (by decide)
  obtain ⟨offset, e104, c104, m104, _⟩ := storeWordAt entry constant (site := reviewed 104) rfl pc104 9 6 8
    ⟨rfl, rfl⟩ (dest104.symm ▸ own104) (dest104.symm ▸ align104)
  have pc108 : offset.cpu.pc = start.place.code + 108#64 := by
    simp [c104, CPU.advance, pc104, BitVec.add_assoc]
  have dest108 : offset.cpu.reg 9 + (16 : BitVec 12).signExtend 64 = start.place.output + 16#64 := by
    change offset.cpu.reg 9#5 + 16#64 = _
    rw [c104]
    exact congrArg (· + 16#64) ptr104
  obtain ⟨own108, align108⟩ := outWord entry fit 16 (by decide) (by decide)
  obtain ⟨count, e108, c108, m108, _⟩ := storeWordAt entry offset (site := reviewed 108) rfl pc108 9 5 16
    ⟨rfl, rfl⟩ (dest108.symm ▸ own108) (dest108.symm ▸ align108)
  have pc112 : count.cpu.pc = start.place.code + 112#64 := by
    simp [c108, CPU.advance, pc108, BitVec.add_assoc]
  obtain ⟨success, e112, c112, m112⟩ := advanceRegister entry count (site := reviewed 112) rfl pc112
    (retireLI count.machine count.cpu count.registers 10 0) (keepsWrite count.cpu 10 _ (by decide))
  have pc114 : success.cpu.pc = start.place.code + 114#64 := by
    simp [c112, CPU.advance, pc_put, pc112, BitVec.add_assoc]
  obtain ⟨after, e114, c114, m114⟩ := advanceRegister entry success (site := reviewed 114) rfl pc114
    (skipRefusal entry success pc114) (fun _ _ => rfl)
  have event102 : observed value.cpu (reviewed 102) = Snappy.ReadLength.RISCV64.site start.place.code 102 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc102]
    rfl
  have event104 : observed constant.cpu (reviewed 104) = Snappy.ReadLength.RISCV64.site start.place.code 104 4
      [⟨.write, start.place.output + 8#64, 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc104]
    change _ ++ ([⟨.write, constant.cpu.reg 9 + (8 : BitVec 12).signExtend 64, 8⟩] : Event) = _
    rw [dest104]
    rfl
  have event108 : observed offset.cpu (reviewed 108) = Snappy.ReadLength.RISCV64.site start.place.code 108 4
      [⟨.write, start.place.output + 16#64, 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc108]
    change _ ++ ([⟨.write, offset.cpu.reg 9 + (16 : BitVec 12).signExtend 64, 8⟩] : Event) = _
    rw [dest108]
    rfl
  have event112 : observed count.cpu (reviewed 112) = Snappy.ReadLength.RISCV64.site start.place.code 112 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc112]
    rfl
  have event114 : observed success.cpu (reviewed 114) = Snappy.ReadLength.RISCV64.site start.place.code 114 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc114]
    rfl
  have len : offset.cpu.reg 5#5 = BitVec.ofNat 64 n := by
    rw [c104, c102, c100]
    simp [reg_put, declared]
  have envelope : constant.cpu.reg 6#5 = 24#64 := by simp [c102, reg_put]
  refine ⟨after, .cons e100 (.cons (event102 ▸ e102) (.cons (event104 ▸ e104) (.cons (event108 ▸ e108)
    (.cons (event112 ▸ e112) (.cons (event114 ▸ e114) (.empty _ _)))))), congrArg CPU.pc c114, ?_, ?_, ?_⟩
  · rw [c114]
    change success.cpu.reg 10#5 = _
    simp [c112, reg_put]
  · rw [c114]
    change success.cpu.reg 2#5 = _
    simp [c112, c108, c104, c102, c100, reg_put, sp]
  · rw [m114, m112, m108, dest108, (show offset.cpu.reg 5 = _ from len),
      m104, dest104, (show constant.cpu.reg 6 = _ from envelope), m102, m100]
    rfl

end Snappy.Uncompress.RISCV64
