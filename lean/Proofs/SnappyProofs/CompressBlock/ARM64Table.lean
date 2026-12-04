import SnappyProofs.CompressBlock.ARM64ProbeFrame

namespace Snappy.CompressBlock.ARM64

open Arm64

private def compareLength : Instr := .addSubImm .W64 .SUBS .xzr .x4 17 false
private def branchSmall : Instr := .bCond .CC 0x2a0#64
private def initialShift : Instr := .moveWide .W64 .MOVZ .x6 24 0
private def initialEntries : Instr := .moveWide .W64 .MOVZ .x7 256 0

/-- On inputs of at least seventeen bytes the fetched prefix reaches the
table sizing loop with its initial 256 entries and 24-bit hash shift. -/
theorem table_setup {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base)
    (descriptorRead : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (lengthRead : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (cursorRead : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (large : 17 ≤ (s.mem.read64 (s.readReg64 .x0 + 8#64)).toNat) :
    ∃ st, CountedSteps base s st 6 ∧ st.pc = base + 24#64 ∧
      st.mem = s.mem ∧ st.status = .Running ∧
      st.readReg64 .x6 = 24 ∧ st.readReg64 .x7 = 256 ∧
      st.readReg64 .x4 = s.mem.read64 (s.readReg64 .x0 + 8#64) ∧
      st.readReg64 .x3 = s.mem.read64 (s.readReg64 .x0) ∧
      st.readReg64 .x5 = s.mem.read64 (s.readReg64 .x2) ∧ st.readReg64 .x1 = s.readReg64 .x1 := by
  have prefixRun := load_steps loaded running pc descriptorRead lengthRead cursorRead
  have readyPC : (inputReady s).pc = base + 8#64 := by
    simp [inputReady, descriptor, State.advancePC, State.writeReg64, pc, BitVec.add_assoc]
  let compared := (program base).evalInst compareLength (inputReady s)
  have compare : FetchedStep base (inputReady s) compared :=
    fetchedAt (s := inputReady s) (index := ⟨2, by rw [Image.arm64_size]; decide⟩)
      (inst := compareLength) loaded running readyPC (by decide +kernel)
  have comparedPC : compared.pc = base + 12#64 := by
    change (inputReady s).pc + 4#64 = _
    rw [readyPC, BitVec.add_assoc]
    rfl
  have carry : compared.pstate.c = true := by
    change (evalAddSub .W64 .SUBS (s.mem.read64 (s.readReg64 .x0 + 8#64)) 17#64 none).2.get!.c = true
    rw [Snappy.ReadLength.ARM64.compare_carry]
    exact decide_eq_true large
  let advance := compared.advancePC
  have branch := fetchedAt (s := compared) (index := ⟨3, by rw [Image.arm64_size]; decide⟩)
    (inst := branchSmall) loaded running comparedPC (by decide +kernel)
  have evalBranch : (program base).evalInst branchSmall compared = advance := by
    change (if !compared.pstate.c then compared.setPC (compared.pc + 0x2a0#64)
      else compared.advancePC) = _
    rw [carry]
    rfl
  rw [evalBranch] at branch
  have advancePC : advance.pc = base + 16#64 := by
    change compared.pc + 4#64 = _
    rw [comparedPC, BitVec.add_assoc]
    rfl
  let shifted := (advance.writeReg64 .x6 24).advancePC
  have setShift : FetchedStep base advance shifted :=
    fetchedAt (s := advance) (index := ⟨4, by rw [Image.arm64_size]; decide⟩)
      (inst := initialShift) loaded running advancePC (by decide +kernel)
  have shiftedPC : shifted.pc = base + 20#64 := by
    change advance.pc + 4#64 = _
    rw [advancePC, BitVec.add_assoc]
    rfl
  let finish := (shifted.writeReg64 .x7 256).advancePC
  have setEntries : FetchedStep base shifted finish :=
    fetchedAt (s := shifted) (index := ⟨5, by rw [Image.arm64_size]; decide⟩)
      (inst := initialEntries) loaded running shiftedPC (by decide +kernel)
  have donePC : finish.pc = base + 24#64 := by
    change shifted.pc + 4#64 = _
    rw [shiftedPC, BitVec.add_assoc]
    rfl
  exact ⟨finish, CountedPath.append prefixRun
    (.step compare (.step branch (.step setShift (.step setEntries (.refl _))))),
    donePC, rfl, running, rfl, rfl, rfl, rfl, rfl, rfl⟩


private def compareCap : Instr := .addSubImm .W64 .SUBS .xzr .x7 4 true
private def branchCap : Instr := .bCond .CS 24
private def compareEntries : Instr := .addSubShift .W64 .SUBS .xzr .x7 .x4 .LSL 0
private def branchEnough : Instr := .bCond .CS 16
private def doubleEntries : Instr := .bitfield .W64 .UBFM .x7 .x7 63 62
private def reduceShift : Instr := .addSubImm .W64 .SUB .x6 .x6 1 false
private def repeatSizing : Instr := .b (-24)

private theorem compareCap_carry (base : Addr) (s : State) :
    ((program base).evalInst compareCap s).pstate.c = decide (16384 ≤ (s.readReg64 .x7).toNat) := by
  change (evalAddSub .W64 .SUBS (s.readReg64 .x7) 16384#64 none).2.get!.c = _
  rw [Snappy.ReadLength.ARM64.compare_carry]
  rfl

private theorem compareEntries_carry (base : Addr) (s : State) :
    ((program base).evalInst compareEntries s).pstate.c =
      decide ((s.readReg64 .x4).toNat ≤ (s.readReg64 .x7).toNat) := by
  change (evalAddSub .W64 .SUBS (s.readReg64 .x7) (s.readReg64 .x4 <<< 0) none).2.get!.c = _
  rw [BitVec.shiftLeft_zero, Snappy.ReadLength.ARM64.compare_carry]

set_option maxHeartbeats 1000000 in
/-- The table size is sufficient once it reaches the input length or the
maximum table size. The linked tests then go straight to initialization. -/
theorem table_size_exit {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 24#64)
    (enough : 16384 ≤ (s.readReg64 .x7).toNat ∨
      (s.readReg64 .x4).toNat ≤ (s.readReg64 .x7).toNat) :
    ∃ st, Within base s st 4 ∧ st.pc = base + 52#64 ∧
      st.mem = s.mem ∧ st.status = .Running ∧ st.regs = s.regs := by
  let cap := (program base).evalInst compareCap s
  have cmpCap : FetchedStep base s cap :=
    fetchedAt (index := ⟨6, by rw [Image.arm64_size]; decide⟩)
      (inst := compareCap) loaded running pc (by decide +kernel)
  have capPC : cap.pc = base + 28#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have capBranch := fetchedAt (s := cap) (index := ⟨7, by rw [Image.arm64_size]; decide⟩)
    (inst := branchCap) loaded running capPC (by decide +kernel)
  by_cases maxed : 16384 ≤ (s.readReg64 .x7).toNat
  · let finish := cap.setPC (base + 52#64)
    have branchEval : (program base).evalInst branchCap cap = finish := by
      change (if cap.pstate.c then cap.setPC (cap.pc + 24#64) else cap.advancePC) = _
      rw [compareCap_carry, decide_eq_true maxed, capPC, BitVec.add_assoc]
      rfl
    rw [branchEval] at capBranch
    exact ⟨finish, ⟨2, .step cmpCap (.step capBranch (.refl _)), by decide⟩, rfl, rfl, running, rfl⟩
  · let test := cap.advancePC
    have branchEval : (program base).evalInst branchCap cap = test := by
      change (if cap.pstate.c then cap.setPC (cap.pc + 24#64) else cap.advancePC) = _
      rw [compareCap_carry, decide_eq_false maxed]
      rfl
    rw [branchEval] at capBranch
    have testPC : test.pc = base + 32#64 := by
      change cap.pc + 4#64 = _
      rw [capPC, BitVec.add_assoc]
      rfl
    let compared := (program base).evalInst compareEntries test
    have compare : FetchedStep base test compared :=
      fetchedAt (s := test) (index := ⟨8, by rw [Image.arm64_size]; decide⟩)
        (inst := compareEntries) loaded running testPC (by decide +kernel)
    have comparedPC : compared.pc = base + 36#64 := by
      change test.pc + 4#64 = _
      rw [testPC, BitVec.add_assoc]
      rfl
    let finish := compared.setPC (base + 52#64)
    have branch := fetchedAt (s := compared) (index := ⟨9, by rw [Image.arm64_size]; decide⟩)
      (inst := branchEnough) loaded running comparedPC (by decide +kernel)
    have enoughEntries : (test.readReg64 .x4).toNat ≤ (test.readReg64 .x7).toNat :=
      enough.resolve_left maxed
    have eval : (program base).evalInst branchEnough compared = finish := by
      change (if compared.pstate.c then compared.setPC (compared.pc + 16#64) else compared.advancePC) = _
      rw [compareEntries_carry, decide_eq_true enoughEntries, comparedPC, BitVec.add_assoc]
      rfl
    rw [eval] at branch
    exact ⟨finish, ⟨4, .step cmpCap (.step capBranch (.step compare (.step branch (.refl _)))), by decide⟩,
      rfl, rfl, running, rfl⟩


set_option maxHeartbeats 2000000 in
/-- An undersized table takes the backward branch with twice the entries
and a shift one bit smaller. The input descriptor remains intact. -/
theorem table_size_grow {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 24#64)
    (underCap : (s.readReg64 .x7).toNat < 16384)
    (underLength : (s.readReg64 .x7).toNat < (s.readReg64 .x4).toNat) :
    ∃ st, CountedSteps base s st 7 ∧ st.pc = s.pc ∧ st.mem = s.mem ∧
      st.status = .Running ∧ st.readReg64 .x7 = s.readReg64 .x7 <<< 1 ∧
      st.readReg64 .x6 = s.readReg64 .x6 - 1 ∧ SpanFrame s st := by
  let cap := (s.setPState (evalAddSub .W64 .SUBS (s.readReg64 .x7) 16384#64 none).2.get!).advancePC
  have capEq : (program base).evalInst compareCap s = cap := rfl
  have cmpCap : FetchedStep base s cap := by
    rw [← capEq]
    exact fetchedAt (index := ⟨6, by rw [Image.arm64_size]; decide⟩)
      (inst := compareCap) loaded running pc (by decide +kernel)
  have capPC : cap.pc = base + 28#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let test := cap.advancePC
  have capBranch := fetchedAt (s := cap) (index := ⟨7, by rw [Image.arm64_size]; decide⟩)
    (inst := branchCap) loaded running capPC (by decide +kernel)
  have capEval : (program base).evalInst branchCap cap = test := by
    change (if cap.pstate.c then cap.setPC (cap.pc + 24#64) else cap.advancePC) = _
    have carry : cap.pstate.c = false := by
      rw [← capEq, compareCap_carry]
      exact decide_eq_false (Nat.not_le_of_gt underCap)
    rw [carry]
    rfl
  rw [capEval] at capBranch
  have testPC : test.pc = base + 32#64 := by
    change cap.pc + 4#64 = _
    rw [capPC, BitVec.add_assoc]
    rfl
  let compared := (test.setPState (evalAddSub .W64 .SUBS (s.readReg64 .x7)
    (s.readReg64 .x4 <<< 0) none).2.get!).advancePC
  have comparedEq : (program base).evalInst compareEntries test = compared := rfl
  have compare : FetchedStep base test compared := by
    rw [← comparedEq]
    exact fetchedAt (s := test) (index := ⟨8, by rw [Image.arm64_size]; decide⟩)
      (inst := compareEntries) loaded running testPC (by decide +kernel)
  have comparedPC : compared.pc = base + 36#64 := by
    change test.pc + 4#64 = _
    rw [testPC, BitVec.add_assoc]
    rfl
  let below := compared.advancePC
  have branch := fetchedAt (s := compared) (index := ⟨9, by rw [Image.arm64_size]; decide⟩)
    (inst := branchEnough) loaded running comparedPC (by decide +kernel)
  have insufficient : ¬(test.readReg64 .x4).toNat ≤ (test.readReg64 .x7).toNat :=
    Nat.not_le_of_gt underLength
  have branchEval : (program base).evalInst branchEnough compared = below := by
    change (if compared.pstate.c then compared.setPC (compared.pc + 16#64) else compared.advancePC) = _
    have carry : compared.pstate.c = false := by
      rw [← comparedEq, compareEntries_carry]
      exact decide_eq_false insufficient
    rw [carry]
    rfl
  rw [branchEval] at branch
  have belowPC : below.pc = base + 40#64 := by
    change compared.pc + 4#64 = _
    rw [comparedPC, BitVec.add_assoc]
    rfl
  let expanded := (below.writeReg64 .x7 (s.readReg64 .x7 <<< 1)).advancePC
  have expand := fetchedAt (s := below) (index := ⟨10, by rw [Image.arm64_size]; decide⟩)
    (inst := doubleEntries) loaded running belowPC (by decide +kernel)
  have expandEval : (program base).evalInst doubleEntries below = expanded := by
    have bitfield (x : Addr) : evalBitfield .W64 .UBFM x x 63 62 = x <<< 1 := by
      have ubfm : ((BitfieldOp.UBFM : BitfieldOp) == .UBFM) = true := rfl
      have notSbfm : ((BitfieldOp.UBFM : BitfieldOp) == .SBFM) = false := rfl
      simp [evalBitfield, ubfm, notSbfm]
    change (below.writeReg64 .x7 (evalBitfield .W64 .UBFM
      (s.readReg64 .x7) (s.readReg64 .x7) 63 62)).advancePC = _
    rw [bitfield]
  rw [expandEval] at expand
  have expandedPC : expanded.pc = base + 44#64 := by
    change below.pc + 4#64 = _
    rw [belowPC, BitVec.add_assoc]
    rfl
  let shifted := (expanded.writeReg64 .x6 (s.readReg64 .x6 - 1)).advancePC
  have adjust := fetchedAt (s := expanded) (index := ⟨11, by rw [Image.arm64_size]; decide⟩)
    (inst := reduceShift) loaded running expandedPC (by decide +kernel)
  have adjustEval : (program base).evalInst reduceShift expanded = shifted := by
    have subtract (v : Addr) : (evalAddSub .W64 .SUB v 1 none).1 = v - 1 := by
      simp only [evalAddSub, AddWithCarry64]
      bv_normalize
    change (expanded.writeReg64 .x6 (evalAddSub .W64 .SUB (s.readReg64 .x6) 1 none).1).advancePC = _
    rw [subtract]
  rw [adjustEval] at adjust
  have shiftedPC : shifted.pc = base + 48#64 := by
    change expanded.pc + 4#64 = _
    rw [expandedPC, BitVec.add_assoc]
    rfl
  let finish := shifted.setPC s.pc
  have back := fetchedAt (s := shifted) (index := ⟨12, by rw [Image.arm64_size]; decide⟩)
    (inst := repeatSizing) loaded running shiftedPC (by decide +kernel)
  have backEval : (program base).evalInst repeatSizing shifted = finish := by
    change shifted.setPC (shifted.pc + (-24#64)) = shifted.setPC s.pc
    rw [shiftedPC, pc, BitVec.add_assoc]
    rfl
  rw [backEval] at back
  exact ⟨finish, .step cmpCap (.step capBranch (.step compare (.step branch
    (.step expand (.step adjust (.step back (.refl _))))))), rfl, rfl, running, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

end Snappy.CompressBlock.ARM64
