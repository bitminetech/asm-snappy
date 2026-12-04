import SnappyProofs.UncompressBlock.RISCV64Position
import SnappyProofs.UncompressBlock.RISCV64Finish

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterBranch afterBranchView)

private theorem tag_encodings :
    AtEncoding 14 4 (.BTYPE (276, .Regidx 13, .Regidx 12, .BGEU)) ∧
    AtEncoding 18 4 (.LOAD (0, .Regidx 12, .Regidx 17, true, 1)) ∧
    AtEncoding 22 2 (.C_ADDI (1, .Regidx 12)) ∧
    AtEncoding 24 4 (.ITYPE (3, .Regidx 17, .Regidx 5, .ANDI)) ∧
    AtEncoding 28 4 (.BTYPE (98, .Regidx 0, .Regidx 5, .BNE)) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem tag_mask (tag : UInt8) :
    tag.toBitVec.zeroExtend 64 &&& 3#64 = BitVec.ofNat 64 (tag.toNat % 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (tag.toBitVec.zeroExtend 64).toNat &&& (2 ^ 2 - 1) = (BitVec.ofNat 64 (tag.toNat % 4)).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
  exact congrArg (· % 4) (by
    change (tag.toBitVec.zeroExtend 64).toNat = tag.toBitVec.toNat
    simp [BitVec.zeroExtend])

def tagSchedule (place : Placement) (consumed : Nat) : List Event :=
  [scheduled place.code 14, scheduled place.code 18 [⟨.read, addressAt place.source.base consumed, 1⟩],
    scheduled place.code 22, scheduled place.code 24, scheduled place.code 28]

structure TagResult (call : Invocation) (before after : View) (consumed : Nat) (produced : ByteArray)
    (tag : UInt8) (trace : List Event) : Prop where
  length : trace.length = 5
  schedule : trace = tagSchedule call.place consumed
  replay : ScopedPath call.place trace before.machine after.machine
  position : Position call after (consumed + 1) produced
  pc : after.registers.pc = call.place.code + (if tag.toNat % 4 = 0 then 32#64 else 126#64)
  tagWord : after.registers.reg 17 = tag.toBitVec.zeroExtend 64
  kindWord : after.registers.reg 5 = BitVec.ofNat 64 (tag.toNat % 4)
  memory : after.memory = before.memory

theorem replay_tag {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (atLoop : LoopEntry call current consumed produced)
    (available : consumed < call.place.source.size) :
    ∃ final trace, TagResult call current final consumed produced
      (call.place.input[consumed]'(by rw [entry.inputSize]; exact available)) trace := by
  obtain ⟨p, pc⟩ := atLoop
  let tag := call.place.input[consumed]'(by rw [entry.inputSize]; exact available)
  have endTarget : current.registers.pc + (276 : BitVec 13).signExtend 64 = addressAt call.place.code 290 := by
    rw [pc, addressAt, BitVec.add_assoc]
    rfl
  have notEnd : branchTaken .BGEU (current.registers.reg 12) (current.registers.reg 13) = false := by
    have beforeEnd := (p.source_order entry).mpr available
    simpa [branchTaken] using (Nat.not_le_of_lt beforeEnd)
  have checked := replay_branch 12 13 276 .BGEU tag_encodings.1 entry p.machine pc
    (evenAt entry endTarget (by decide))
  rw [notEnd] at checked
  let opened : View := ⟨afterBranch current.machine current.registers false 276, current.registers.advance 4, current.memory⟩
  have openedLive : Live call opened := checked.2
  have openedPC : opened.registers.pc = addressAt call.place.code 18 := by
    rw [show opened.registers.pc = current.registers.pc + 4#64 from rfl, pc, addressAt, BitVec.add_assoc]
    rfl
  have reads : PermittedRead call.place (opened.registers.reg 12 + (0 : BitVec 12).signExtend 64) 1 := by
    change PermittedRead call.place (current.registers.reg 12 + 0#64) 1
    rw [BitVec.add_zero]
    exact p.source_readable entry available
  have fetched := replay_load .byte 12 17 0 tag_encodings.2.1 entry openedLive openedPC
    (.inl ⟨rfl, rfl⟩) reads (.inl rfl) rfl
  have loadedWord : Width.byte.load opened.memory (opened.registers.reg 12 + (0 : BitVec 12).signExtend 64) =
      tag.toBitVec.zeroExtend 64 := by
    change (current.memory.read8 (current.registers.reg 12 + 0#64)).zeroExtend 64 = _
    rw [BitVec.add_zero, p.input_byte entry available]
  dsimp only at fetched
  rw [loadedWord] at fetched
  let tagged := writeView opened 4 17 (tag.toBitVec.zeroExtend 64)
  have taggedPC : tagged.registers.pc = addressAt call.place.code 22 := by
    rw [writeView_pc, openedPC]
    exact address_add _ 18 4
  have advanced := replay_addi_compressed 12 1 tag_encodings.2.2.1 entry (current := tagged) fetched.2 taggedPC
  let cursor := writeView tagged 2 12 (tagged.registers.reg 12 + 1)
  have cursorPC : cursor.registers.pc = addressAt call.place.code 24 := by
    rw [writeView_pc, taggedPC]
    exact address_add _ 22 2
  have masked := replay_immediate 5 17 3 .ANDI tag_encodings.2.2.2.1 entry (current := cursor) advanced.2 cursorPC
  let maskedView := writeView cursor 4 5 (cursor.registers.reg 17 &&& 3#64)
  have maskedPC : maskedView.registers.pc = addressAt call.place.code 28 := by
    rw [writeView_pc, cursorPC]
    exact address_add _ 24 4
  have tagStable : cursor.registers.reg 17 = tag.toBitVec.zeroExtend 64 := by
    rw [writeView_other _ _ _ _ _ (by decide), writeView_dest _ _ _ _ (by decide)]
  have maskValue : maskedView.registers.reg 5 = BitVec.ofNat 64 (tag.toNat % 4) := by
    rw [writeView_dest _ _ _ _ (by decide), tagStable]
    exact tag_mask tag
  have branchTo : maskedView.registers.pc + (98 : BitVec 13).signExtend 64 = addressAt call.place.code 126 := by
    rw [maskedPC]
    exact address_add _ 28 98
  let takeCopy := branchTaken .BNE (maskedView.registers.reg 5) (maskedView.registers.reg 0)
  let final : View := ⟨afterBranch maskedView.machine maskedView.registers takeCopy 98,
    afterBranchView maskedView.registers takeCopy 98, maskedView.memory⟩
  have last := replay_branch 5 0 98 .BNE tag_encodings.2.2.2.2 entry masked.2 maskedPC
    (evenAt entry branchTo (by decide))
  have spare (r : Reg) (notTag : r ≠ 17) (notCursor : r ≠ 12) (notKind : r ≠ 5) :
      final.registers.reg r = current.registers.reg r := by
    change maskedView.registers.reg r = _
    rw [writeView_other _ _ _ _ _ notKind, writeView_other _ _ _ _ _ notCursor,
      writeView_other _ _ _ _ _ notTag]
    rfl
  have movedCursor : final.registers.reg 12 = addressAt call.place.source.base (consumed + 1) := by
    change maskedView.registers.reg 12 = _
    rw [writeView_other _ _ _ _ _ (by decide), writeView_dest _ _ _ _ (by decide),
      writeView_other _ _ _ _ _ (by decide)]
    change current.registers.reg 12 + 1#64 = _
    rw [p.source]
    exact address_add _ _ 1
  have select : takeCopy = decide (tag.toNat % 4 ≠ 0) := by
    unfold takeCopy branchTaken
    have zero : maskedView.registers.reg 0 = 0#64 := rfl
    rw [maskValue, zero]
    by_cases literal : tag.toNat % 4 = 0
    · rw [literal]
      rfl
    · have different : BitVec.ofNat 64 (tag.toNat % 4) ≠ 0#64 := by
        intro equal
        have numeric := congrArg BitVec.toNat equal
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tag.toNat % 4 < 2 ^ 64)] at numeric
        exact literal numeric
      simp [different, literal]
  refine ⟨final, _, ⟨rfl, ?_, ((((checked.1.append fetched.1).append advanced.1).append masked.1).append
    last.1), ?_, ?_, ?_, maskValue, rfl⟩⟩
  · have first := scheduled_at (data := []) pc (by rw [tag_encodings.1.exact]; rfl)
    have readEvent : observed opened.registers (exactSite 18) =
        scheduled call.place.code 18 [⟨.read, addressAt call.place.source.base consumed, 1⟩] := by
      apply scheduled_at openedPC
      rw [tag_encodings.2.1.exact]
      change ([⟨.read, current.registers.reg 12 + 0#64, 1⟩] : Event) = _
      rw [BitVec.add_zero, p.source]
    have advanceEvent := scheduled_at (data := []) taggedPC (by rw [tag_encodings.2.2.1.exact]; rfl)
    have maskEvent := scheduled_at (data := []) cursorPC (by rw [tag_encodings.2.2.2.1.exact]; rfl)
    have lastEvent := scheduled_at (data := []) maskedPC (by rw [tag_encodings.2.2.2.2.exact]; rfl)
    rw [first, readEvent, advanceEvent, maskEvent]
    change [scheduled call.place.code 14,
      scheduled call.place.code 18 [⟨.read, addressAt call.place.source.base consumed, 1⟩],
      scheduled call.place.code 22, scheduled call.place.code 24, observed maskedView.registers (exactSite 28)] = _
    rw [lastEvent]
    rfl
  · refine ⟨last.2, by omega, p.outputBound, movedCursor, ?_, ?_, ?_, ?_, p.initialized, ?_⟩
    · exact (spare 13 (by decide) (by decide) (by decide)).trans p.inputEnd
    · exact (spare 14 (by decide) (by decide) (by decide)).trans p.outputBase
    · exact (spare 15 (by decide) (by decide) (by decide)).trans p.outputEnd
    · exact (spare 16 (by decide) (by decide) (by decide)).trans p.output
    · intro r keep
      have cannot (n : Reg) (scratch : ¬PreservedRegister n) : r ≠ n :=
        fun equal => scratch (equal ▸ keep)
      exact (spare r (cannot 17 (by decide)) (cannot 12 (by decide)) (cannot 5 (by decide))).trans (p.abi r keep)
  · change (if takeCopy then maskedView.registers.pc + 98#64 else maskedView.registers.pc + 4#64) =
      call.place.code + (if tag.toNat % 4 = 0 then 32#64 else 126#64)
    rw [select]
    by_cases literal : tag.toNat % 4 = 0
    · have noCopy : decide (tag.toNat % 4 ≠ 0) = false := by simp [literal]
      rw [noCopy, ite_eq_left literal, maskedPC]
      exact address_add _ 28 4
    · have yesCopy : decide (tag.toNat % 4 ≠ 0) = true := by simp [literal]
      rw [yesCopy, ite_eq_right literal]
      exact branchTo
  · change maskedView.registers.reg 17 = _
    rw [writeView_other _ _ _ _ _ (by decide)]
    exact tagStable

end Snappy.UncompressBlock.RISCV64
