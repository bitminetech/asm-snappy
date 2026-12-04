import SnappyProofs.CompressBlock.ARM64ProbeFrame

namespace Snappy.CompressBlock.ARM64

open Arm64

private def initSkip : Instr := .moveWide .W64 .MOVZ .x13 32 0
private def seedPosition : Instr := .logicalShift .W64 .ORR .x14 .xzr .x10 .LSL 0
private def takePosition : Instr := .logicalShift .W64 .ORR .x10 .xzr .x14 .LSL 0
private def skipStride : Instr := .bitfield .W64 .UBFM .x16 .x13 5 63
private def nextPosition : Instr := .addSubShift .W64 .ADD .x14 .x10 .x16 .LSL 0
private def growSkip : Instr := .addSubShift .W64 .ADD .x13 .x13 .x16 .LSL 0
private def comparePosition : Instr := .addSubShift .W64 .SUBS .xzr .x14 .x8 .LSL 0
private def branchPastEnd : Instr := .bCond .HI 0x1a4

/-- The first search iteration uses skip 32 and the position seeded by
the caller (either byte one or the position following a previous match). -/
theorem search_setup {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 104#64) :
    ∃ st, CountedSteps base s st 2 ∧ st.pc = base + 112#64 ∧
      st.mem = s.mem ∧ st.status = .Running ∧
      st.readReg64 .x13 = 32 ∧ st.readReg64 .x14 = s.readReg64 .x10 ∧
      st.readReg64 .x11 = s.readReg64 .x11 ∧ ProbeFrame s st := by
  let skip := (s.writeReg64 .x13 32).advancePC
  have first : FetchedStep base s skip :=
    fetchedAt (s := s) (index := ⟨26, by rw [Image.arm64_size]; decide⟩)
      (inst := initSkip) loaded running pc (by decide +kernel)
  have skipPC : skip.pc = base + 108#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let finish := (skip.writeReg64 .x14 (s.readReg64 .x10)).advancePC
  have seed := fetchedAt (s := skip) (index := ⟨27, by rw [Image.arm64_size]; decide⟩)
    (inst := seedPosition) loaded running skipPC (by decide +kernel)
  have seedEval : (program base).evalInst seedPosition skip = finish := by
    change (skip.writeReg64 .x14 (0#64 ||| (s.readReg64 .x10 <<< 0))).advancePC = _
    simp [finish]
  rw [seedEval] at seed
  have donePC : finish.pc = base + 112#64 := by
    change skip.pc + 4#64 = _
    rw [skipPC, BitVec.add_assoc]
    rfl
  exact ⟨finish, .step first (.step seed (.refl _)), donePC, rfl, running, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem immediateAdd (x y : Addr) : (evalAddSub .W64 .ADD x (y <<< 0) none).1 = x + y := by
  simp only [evalAddSub, AddWithCarry64]
  bv_normalize

/-- The linked skip arithmetic has no memory access. It consumes the
current candidate and computes the next position and skip counter. -/
theorem search_advance {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 112#64) :
    ∃ st, CountedSteps base s st 4 ∧ st.pc = base + 128#64 ∧
      st.mem = s.mem ∧ st.status = .Running ∧
      st.readReg64 .x10 = s.readReg64 .x14 ∧
      st.readReg64 .x16 = s.readReg64 .x13 >>> 5 ∧
      st.readReg64 .x14 = s.readReg64 .x14 + (s.readReg64 .x13 >>> 5) ∧
      st.readReg64 .x13 = s.readReg64 .x13 + (s.readReg64 .x13 >>> 5) ∧
      st.readReg64 .x8 = s.readReg64 .x8 ∧ ProbeFrame s st ∧
      st.readReg64 .x11 = s.readReg64 .x11 := by
  let active := (s.writeReg64 .x10 (s.readReg64 .x14)).advancePC
  have toActive := fetchedAt (s := s) (index := ⟨28, by rw [Image.arm64_size]; decide⟩)
    (inst := takePosition) loaded running pc (by decide +kernel)
  have activeEval : (program base).evalInst takePosition s = active := by
    change (s.writeReg64 .x10 (0#64 ||| (s.readReg64 .x14 <<< 0))).advancePC = _
    simp [active]
  rw [activeEval] at toActive
  have activePC : active.pc = base + 116#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let stride := s.readReg64 .x13 >>> 5
  let spaced := (active.writeReg64 .x16 stride).advancePC
  have shift := fetchedAt (s := active) (index := ⟨29, by rw [Image.arm64_size]; decide⟩)
    (inst := skipStride) loaded running activePC (by decide +kernel)
  have shiftEval : (program base).evalInst skipStride active = spaced := by
    have mask (a b : Addr) : evalBitfield .W64 .UBFM a b 5 63 = b >>> 5 := by
      have ubfm : ((BitfieldOp.UBFM : BitfieldOp) == .UBFM) = true := rfl
      simp [evalBitfield, ubfm]
    change (active.writeReg64 .x16 (evalBitfield .W64 .UBFM
      (s.readReg64 .x16) (s.readReg64 .x13) 5 63)).advancePC = _
    rw [mask]
  rw [shiftEval] at shift
  have spacedPC : spaced.pc = base + 120#64 := by
    change active.pc + 4#64 = _
    rw [activePC, BitVec.add_assoc]
    rfl
  let moved := (spaced.writeReg64 .x14 (s.readReg64 .x14 + stride)).advancePC
  have move := fetchedAt (s := spaced) (index := ⟨30, by rw [Image.arm64_size]; decide⟩)
    (inst := nextPosition) loaded running spacedPC (by decide +kernel)
  have moveEval : (program base).evalInst nextPosition spaced = moved := by
    change (spaced.writeReg64 .x14 (evalAddSub .W64 .ADD (s.readReg64 .x14)
      (stride <<< 0) none).1).advancePC = _
    rw [immediateAdd]
  rw [moveEval] at move
  have movedPC : moved.pc = base + 124#64 := by
    change spaced.pc + 4#64 = _
    rw [spacedPC, BitVec.add_assoc]
    rfl
  let finish := (moved.writeReg64 .x13 (s.readReg64 .x13 + stride)).advancePC
  have grow := fetchedAt (s := moved) (index := ⟨31, by rw [Image.arm64_size]; decide⟩)
    (inst := growSkip) loaded running movedPC (by decide +kernel)
  have growEval : (program base).evalInst growSkip moved = finish := by
    change (moved.writeReg64 .x13 (evalAddSub .W64 .ADD (s.readReg64 .x13)
      (stride <<< 0) none).1).advancePC = _
    rw [immediateAdd]
  rw [growEval] at grow
  have donePC : finish.pc = base + 128#64 := by
    change moved.pc + 4#64 = _
    rw [movedPC, BitVec.add_assoc]
    rfl
  exact ⟨finish, .step toActive (.step shift (.step move (.step grow (.refl _)))),
    donePC, rfl, running, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩


theorem compare_zero (a b : Addr) :
    (evalAddSub .W64 .SUBS a b none).2.get!.z = (a == b) := by
  change ((1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).truncate 64 == 0#64) = (a == b)
  have diff : (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).truncate 64 = a - b := by
    apply BitVec.eq_of_toNat_eq
    change ((1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64).toNat = _
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not]
    have ha := a.isLt
    have hb := b.isLt
    change ((1 + (((2 ^ 64 - 1 - b.toNat) % 2 ^ 65 + a.toNat % 2 ^ 65) %
      2 ^ 65)) % 2 ^ 65) % 2 ^ 64 =
      (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64
    omega
  rw [diff]
  by_cases equal : a = b
  · subst a
    simp
  · have nonzero : a - b ≠ 0#64 := by
      intro zero
      apply equal
      rw [← BitVec.sub_add_cancel a b, zero, BitVec.zero_add]
    rw [beq_eq_false_iff_ne.mpr nonzero, beq_eq_false_iff_ne.mpr equal]

/-- The skip loop branches to the final literal before trying to load
a candidate whose next position exceeds the margin. -/
theorem search_guard {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 128#64) :
    ∃ st, CountedSteps base s st 2 ∧ st.mem = s.mem ∧ st.status = .Running ∧ st.regs = s.regs ∧
      st.pc = (if (s.readReg64 .x8).toNat < (s.readReg64 .x14).toNat
        then base + 0x228#64 else base + 136#64) := by
  let next := s.readReg64 .x14
  let limit := s.readReg64 .x8
  let compared := (program base).evalInst comparePosition s
  have cmp : FetchedStep base s compared :=
    fetchedAt (s := s) (index := ⟨32, by rw [Image.arm64_size]; decide⟩)
      (inst := comparePosition) loaded running pc (by decide +kernel)
  have cmpPC : compared.pc = base + 132#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have carry : compared.pstate.c = decide (limit.toNat ≤ next.toNat) := by
    change (evalAddSub .W64 .SUBS next (limit <<< 0) none).2.get!.c = _
    rw [BitVec.shiftLeft_zero, Snappy.ReadLength.ARM64.compare_carry]
  have zero : compared.pstate.z = (next == limit) := by
    change (evalAddSub .W64 .SUBS next (limit <<< 0) none).2.get!.z = _
    rw [BitVec.shiftLeft_zero, compare_zero]
  let target := if limit.toNat < next.toNat then base + 0x228#64 else base + 136#64
  let finish := compared.setPC target
  have branch := fetchedAt (s := compared) (index := ⟨33, by rw [Image.arm64_size]; decide⟩)
    (inst := branchPastEnd) loaded running cmpPC (by decide +kernel)
  have branchEval : (program base).evalInst branchPastEnd compared = finish := by
    change (if compared.pstate.c && !compared.pstate.z then
      compared.setPC (compared.pc + 0x1a4#64) else compared.advancePC) = _
    have fallthrough : compared.advancePC = compared.setPC (base + 136#64) := by
      change compared.setPC (compared.pc + 4#64) = _
      rw [cmpPC, BitVec.add_assoc]
      rfl
    rw [carry, zero, cmpPC, BitVec.add_assoc, fallthrough]
    change (if decide (limit.toNat ≤ next.toNat) && !(next == limit) then
      compared.setPC (base + 0x228#64) else compared.setPC (base + 136#64)) = _
    by_cases past : limit.toNat < next.toNat
    · have unequal : next ≠ limit := by intro eq; rw [eq] at past; omega
      rw [decide_eq_true (Nat.le_of_lt past), beq_eq_false_iff_ne.mpr unequal]
      simp only [Bool.not_false, Bool.and_self, ↓reduceIte, finish, target, past]
    · by_cases equal : next = limit
      · rw [equal, beq_self_eq_true]
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, finish,
          target, past]
      · have below : ¬ limit.toNat ≤ next.toNat := by
          intro le
          exact equal (BitVec.eq_of_toNat_eq (by omega))
        rw [decide_eq_false below]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, finish, target, past]
  rw [branchEval] at branch
  exact ⟨finish, .step cmp (.step branch (.refl _)), rfl, running, rfl, rfl⟩

end Snappy.CompressBlock.ARM64
