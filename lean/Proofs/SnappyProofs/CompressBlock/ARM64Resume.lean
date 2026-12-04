import SnappyProofs.CompressBlock.ARM64Hash
import SnappyProofs.CompressBlock.ARM64MatchWords

namespace Snappy.CompressBlock.ARM64
open Arm64

private def priorIndex : Instr := .addSubImm .W64 .SUB .x16 .x10 1 false
private def loadWindow : Instr := .ldr .W64 .X64 false .x16 (.RegOffset .x3 .x16 .UXTX 0)
private def resumeMul : Instr := .dataProc3 .W32 .MADD .x17 .x16 .x12 .xzr
private def resumeShift : Instr := .dataProc2 .W32 .LSRV .x17 .x17 .x6

def resumeWindow (s : State) : Addr := s.readReg64 .x3 + (s.readReg64 .x10 - 1)

/-- The post-copy path loads the enclosing eight-byte window so that it
can hash both the preceding and current source positions. -/
theorem resume_load {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 476#64)
    (readable : s.mem.canRead (resumeWindow s) 8 = true) :
    ∃ st, CountedSteps base s st 2 ∧ st.pc = base + 484#64 ∧ st.mem = s.mem ∧
      st.status = .Running ∧ st.readReg64 .x16 = s.mem.read64 (resumeWindow s) ∧
      st.readReg64 .x10 = s.readReg64 .x10 ∧ ProbeFrame s st := by
  let prior := s.readReg64 .x10 - 1
  let address := resumeWindow s
  let indexed := (s.writeReg64 .x16 prior).advancePC
  have index := fetchedAt (s := s) (index := ⟨119, by rw [Image.arm64_size]; decide⟩)
    (inst := priorIndex) loaded running pc (by decide +kernel)
  have indexEval : (program base).evalInst priorIndex s = indexed := by
    have sub (x : Addr) : (evalAddSub .W64 .SUB x 1 none).1 = x - 1 := by
      simp only [evalAddSub, AddWithCarry64]
      bv_normalize
    change (s.writeReg64 .x16 (evalAddSub .W64 .SUB (s.readReg64 .x10) 1 none).1).advancePC = _
    rw [sub]
  rw [indexEval] at index
  have indexedPC : indexed.pc = base + 480#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let finish := (indexed.writeReg .W64 .x16 (s.mem.read64 address)).advancePC
  have window := fetchedAt (s := indexed) (index := ⟨120, by rw [Image.arm64_size]; decide⟩)
    (inst := loadWindow) loaded running indexedPC (by decide +kernel)
  have evalLoad : (program base).evalInst loadWindow indexed = finish := by
    have source : indexed.readReg64 (.gpr 3#5) + indexed.readReg64 .x16 = address := rfl
    have memory : indexed.mem = s.mem := rfl
    simp [Program.evalInst, loadWindow, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, extendVal, MemWidth.bytes, Reg.x3,
      source, memory, readable, Memory.readSized, finish, address]
  rw [evalLoad] at window
  have finishPC : finish.pc = base + 484#64 := by
    change indexed.pc + 4#64 = _
    rw [indexedPC, BitVec.add_assoc]
    rfl
  exact ⟨finish, .step index (.step window (.refl _)), finishPC, rfl, running, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem hash_retire {base : Addr} {s : State} {mulSite shiftSite : Fin Image.arm64Words.length}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * mulSite.val))
    (nextPC : s.pc + 4#64 = base + BitVec.ofNat 64 (4 * shiftSite.val))
    (mulDecode : decode Image.arm64Words[mulSite] = some resumeMul)
    (shiftDecode : decode Image.arm64Words[shiftSite] = some resumeShift)
    (multiplier : s.readReg32 .x12 = hashMultiplier) (shift : (s.readReg32 .x6).toNat < 32) :
    ∃ st, CountedSteps base s st 2 ∧ st.pc = s.pc + 8#64 ∧ st.mem = s.mem ∧
      st.status = .Running ∧ st.readReg64 .x10 = s.readReg64 .x10 ∧
      st.readReg64 .x16 = s.readReg64 .x16 ∧ ProbeFrame s st ∧
      st.readReg64 .x17 = (hashIndex (s.readReg32 .x16) (s.readReg32 .x6).toNat).zeroExtend 64 := by
  let product := s.readReg32 .x16 * hashMultiplier
  let multiplied := (s.writeReg .W32 .x17 (product.zeroExtend 64)).advancePC
  have mul := fetchedAt (s := s) (index := mulSite) loaded running pc mulDecode
  have evalMul : (program base).evalInst resumeMul s = multiplied := by
    change (s.writeReg .W32 .x17 ((0#32 + s.readReg32 .x16 * s.readReg32 .x12).zeroExtend 64)).advancePC = _
    rw [multiplier, BitVec.zero_add]
  rw [evalMul] at mul
  let result := hashIndex (s.readReg32 .x16) (s.readReg32 .x6).toNat
  let final := (multiplied.writeReg .W32 .x17 (result.zeroExtend 64)).advancePC
  have shr := fetchedAt (s := multiplied) (index := shiftSite) loaded running nextPC shiftDecode
  have truncate (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by bv_normalize
  have evalShr : (program base).evalInst resumeShift multiplied = final := by
    have value : multiplied.readReg32 .x17 = product := by
      change (((product.zeroExtend 64).truncate 32).zeroExtend 64).truncate 32 = product
      rw [truncate, truncate]
    change (multiplied.writeReg .W32 .x17 ((shift32
      ((multiplied.readReg32 .x17).zeroExtend 64 |>.truncate 32) .LSR
      ((s.readReg32 .x6).zeroExtend 64 |>.truncate 32 |>.toNat)).zeroExtend 64)).advancePC = _
    rw [value, truncate, truncate]
    simp only [shift32, Nat.mod_eq_of_lt shift]
    rfl
  rw [evalShr] at shr
  have finishPC : final.pc = s.pc + 8#64 := by
    change s.pc + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  refine ⟨final, .step mul (.step shr (.refl _)), finishPC, rfl, running, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  change ((result.zeroExtend 64).truncate 32).zeroExtend 64 = result.zeroExtend 64
  rw [truncate]

/-- The post-copy path hashes the low four bytes of the loaded window
into the table index register, at either of its two linked hash sites. -/
theorem resume_hash {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 484#64 ∨ s.pc = base + 504#64)
    (multiplier : s.readReg32 .x12 = hashMultiplier) (shift : (s.readReg32 .x6).toNat < 32) :
    ∃ st, CountedSteps base s st 2 ∧ st.pc = s.pc + 8#64 ∧ st.mem = s.mem ∧
      st.status = .Running ∧ st.readReg64 .x10 = s.readReg64 .x10 ∧
      st.readReg64 .x16 = s.readReg64 .x16 ∧ ProbeFrame s st ∧
      st.readReg64 .x17 = (hashIndex (s.readReg32 .x16) (s.readReg32 .x6).toNat).zeroExtend 64 := by
  rcases pc with a | b
  · exact hash_retire (mulSite := ⟨121, by rw [Image.arm64_size]; decide⟩)
      (shiftSite := ⟨122, by rw [Image.arm64_size]; decide⟩) loaded running a
      (by rw [a, BitVec.add_assoc]; rfl) (by decide +kernel) (by decide +kernel) multiplier shift
  · exact hash_retire (mulSite := ⟨126, by rw [Image.arm64_size]; decide⟩)
      (shiftSite := ⟨127, by rw [Image.arm64_size]; decide⟩) loaded running b
      (by rw [b, BitVec.add_assoc]; rfl) (by decide +kernel) (by decide +kernel) multiplier shift


private def previousPosition : Instr := .addSubImm .W64 .SUB .x0 .x10 1 false
private def savePrevious : Instr := .str .H16 .x0 (.RegOffset .x1 .x17 .UXTX 1)
private def shiftWindow : Instr := .bitfield .W64 .UBFM .x16 .x16 8 63

def resumeSlot (s : State) : Addr := s.readReg64 .x1 + (s.readReg64 .x17 <<< 1)

/-- The preceding position is stored into its hash slot before the
second hash lookup. -/
theorem resume_store_prior {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 492#64)
    (grant : s.mem.canWrite (resumeSlot s) 2 = true) :
    ∃ st, CountedSteps base s st 2 ∧ st.pc = base + 500#64 ∧
      st.mem = s.mem.write16 (resumeSlot s) ((s.readReg64 .x10 - 1).truncate 16) ∧
      st.status = .Running ∧ st.readReg64 .x10 = s.readReg64 .x10 ∧
      st.readReg64 .x16 = s.readReg64 .x16 ∧ ProbeFrame s st := by
  let prev := s.readReg64 .x10 - 1
  let computed := (s.writeReg64 .x0 prev).advancePC
  have sub := fetchedAt (s := s) (index := ⟨123, by rw [Image.arm64_size]; decide⟩)
    (inst := previousPosition) loaded running pc (by decide +kernel)
  have subEval : (program base).evalInst previousPosition s = computed := by
    have sub64 (x : Addr) : (evalAddSub .W64 .SUB x 1 none).1 = x - 1 := by
      simp only [evalAddSub, AddWithCarry64]
      bv_normalize
    change (s.writeReg64 .x0 (evalAddSub .W64 .SUB (s.readReg64 .x10) 1 none).1).advancePC = _
    rw [sub64]
  rw [subEval] at sub
  have computedPC : computed.pc = base + 496#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let finish := (computed.setMem (s.mem.write16 (resumeSlot s) (prev.truncate 16))).advancePC
  have store := fetchedAt (s := computed) (index := ⟨124, by rw [Image.arm64_size]; decide⟩)
    (inst := savePrevious) loaded running computedPC (by decide +kernel)
  have storeEval : (program base).evalInst savePrevious computed = finish := by
    have dest : computed.readReg64 (.gpr 1#5) + (computed.readReg64 .x17 <<< 1) =
        resumeSlot s := rfl
    have memory : computed.mem = s.mem := rfl
    have value : computed.readReg64 .x0 = prev := rfl
    simp [Program.evalInst, savePrevious, execInstWithSvc, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Reg.x1, evalAddrMode, extendVal, MemWidth.bytes,
      dest, memory, value, grant, Memory.writeSized, finish]
  rw [storeEval] at store
  have finishPC : finish.pc = base + 500#64 := by
    change computed.pc + 4#64 = _
    rw [computedPC, BitVec.add_assoc]
    rfl
  exact ⟨finish, .step sub (.step store (.refl _)), finishPC, rfl, running, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Drop the first byte of the enclosing window so its next lower
four bytes can be hashed and compared. -/
theorem resume_shift_window {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 500#64 ∨ s.pc = base + 532#64) :
    ∃ st, CountedSteps base s st 1 ∧ st.pc = s.pc + 4#64 ∧
      st.mem = s.mem ∧ st.status = .Running ∧ st.readReg64 .x10 = s.readReg64 .x10 ∧
      st.readReg64 .x16 = s.readReg64 .x16 >>> 8 ∧ ProbeFrame s st := by
  let finish := (s.writeReg64 .x16 (s.readReg64 .x16 >>> 8)).advancePC
  have exec : (program base).evalInst shiftWindow s = finish := by
    have bitfield (word : Addr) : evalBitfield .W64 .UBFM word word 8 63 = word >>> 8 := by
      have ubfm : ((BitfieldOp.UBFM : BitfieldOp) == .UBFM) = true := rfl
      simp [evalBitfield, ubfm]
    change (s.writeReg64 .x16 (evalBitfield .W64 .UBFM (s.readReg64 .x16) (s.readReg64 .x16) 8 63)).advancePC = _
    rw [bitfield]
  have retire : FetchedStep base s finish := by
    rw [← exec]
    rcases pc with a | b
    · exact fetchedAt (index := ⟨125, by rw [Image.arm64_size]; decide⟩)
        (inst := shiftWindow) loaded running a (by decide +kernel)
    · exact fetchedAt (index := ⟨133, by rw [Image.arm64_size]; decide⟩)
        (inst := shiftWindow) loaded running b (by decide +kernel)
  exact ⟨finish, .step retire (.refl _), rfl, rfl, running, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩


private def loadResumeCandidate : Instr := .ldr .W32 .W32 false .x0 (.RegOffset .x3 .x15 .UXTX 0)
private def compareResume : Instr := .addSubShift .W32 .SUBS .xzr .x0 .x16 .LSL 0
private def resumeMatchBranch : Instr := .bCond .EQ (-240)

/-- Compare the candidate word against the current word already in the
window. A match goes directly to extension, without emitting a literal. -/
theorem resume_compare {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 520#64)
    (readable : s.mem.canRead (candidateWordAddress s) 4 = true) :
    ∃ st, CountedSteps base s st 3 ∧ st.mem = s.mem ∧ st.status = .Running ∧
      st.readReg64 .x10 = s.readReg64 .x10 ∧ st.readReg64 .x16 = s.readReg64 .x16 ∧
      st.readReg64 .x15 = s.readReg64 .x15 ∧ ProbeFrame s st ∧
      st.pc = (if s.mem.read32 (candidateWordAddress s) = s.readReg32 .x16
        then base + 288#64 else base + 532#64) := by
  let word := s.mem.read32 (candidateWordAddress s)
  let fetched := (s.writeReg .W32 .x0 (word.zeroExtend 64)).advancePC
  have read := fetchedAt (s := s) (index := ⟨130, by rw [Image.arm64_size]; decide⟩)
    (inst := loadResumeCandidate) loaded running pc (by decide +kernel)
  have readEval : (program base).evalInst loadResumeCandidate s = fetched := by
    have grant : s.mem.canRead (s.readReg64 (.gpr 3#5) + s.readReg64 .x15) 4 = true := readable
    simp [Program.evalInst, loadResumeCandidate, execInstWithSvc, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Reg.x3, evalAddrMode, extendVal, MemWidth.bytes,
      grant, Memory.readSized, fetched, word, candidateWordAddress]
  rw [readEval] at read
  have fetchedPC : fetched.pc = base + 524#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let compared := (program base).evalInst compareResume fetched
  have cmp : FetchedStep base fetched compared :=
    fetchedAt (s := fetched) (index := ⟨131, by rw [Image.arm64_size]; decide⟩)
      (inst := compareResume) loaded running fetchedPC (by decide +kernel)
  have cmpPC : compared.pc = base + 528#64 := by
    change fetched.pc + 4#64 = _
    rw [fetchedPC, BitVec.add_assoc]
    rfl
  have zero : compared.pstate.z = (word == s.readReg32 .x16) := by
    have truncate (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by bv_normalize
    have value : fetched.readReg32 .x0 = word := by
      change (((word.zeroExtend 64).truncate 32).zeroExtend 64).truncate 32 = word
      rw [truncate, truncate]
    have right : fetched.readReg32 .x16 = s.readReg32 .x16 := rfl
    change (evalAddSub .W32 .SUBS ((fetched.readReg32 .x0).zeroExtend 64)
      (shiftVal .W32 ((fetched.readReg32 .x16).zeroExtend 64) .LSL 0) none).2.get!.z = _
    rw [value, right]
    have shift (v : BitVec 32) : shiftVal .W32 (v.zeroExtend 64) .LSL 0 = v.zeroExtend 64 := by
      simp [shiftVal, shift32, truncate]
    rw [shift, compare_word_zero]
  let finish := compared.setPC
    (if word = s.readReg32 .x16 then base + 288#64 else base + 532#64)
  have branch := fetchedAt (s := compared) (index := ⟨132, by rw [Image.arm64_size]; decide⟩)
    (inst := resumeMatchBranch) loaded running cmpPC (by decide +kernel)
  have branchEval : (program base).evalInst resumeMatchBranch compared = finish := by
    change (if compared.pstate.z then compared.setPC (compared.pc + (-240#64))
      else compared.advancePC) = _
    have fall : compared.advancePC = compared.setPC (base + 532#64) := by
      change compared.setPC (compared.pc + 4#64) = _
      rw [cmpPC, BitVec.add_assoc]
      rfl
    rw [zero, fall, cmpPC, BitVec.add_assoc]
    change (if word == s.readReg32 .x16 then compared.setPC (base + 288#64)
      else compared.setPC (base + 532#64)) = _
    by_cases equal : word = s.readReg32 .x16
    · rw [beq_iff_eq.mpr equal]
      simp [finish, equal]
    · rw [beq_eq_false_iff_ne.mpr equal]
      simp [finish, equal]
  rw [branchEval] at branch
  exact ⟨finish, .step read (.step cmp (.step branch (.refl _))), rfl, running,
    rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩


private def restartMul : Instr := .dataProc3 .W32 .MADD .x16 .x16 .x12 .xzr
private def restartShift : Instr := .dataProc2 .W32 .LSRV .x11 .x16 .x6
private def nextStart : Instr := .addSubImm .W64 .ADD .x10 .x10 1 false
private def restartScan : Instr := .b (-444)

/-- On a failed immediate match, hash the following position and
restart the linked skip scan from there. -/
theorem resume_mismatch {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 536#64)
    (multiplier : s.readReg32 .x12 = hashMultiplier) (shift : (s.readReg32 .x6).toNat < 32) :
    ∃ st, CountedSteps base s st 4 ∧ st.mem = s.mem ∧ st.status = .Running ∧
      st.readReg64 .x10 = s.readReg64 .x10 + 1 ∧ ProbeFrame s st ∧
      st.readReg64 .x11 = (hashIndex (s.readReg32 .x16) (s.readReg32 .x6).toNat).zeroExtend 64 ∧
      st.pc = base + 104#64 := by
  let product := s.readReg32 .x16 * hashMultiplier
  let multiplied := (s.writeReg .W32 .x16 (product.zeroExtend 64)).advancePC
  have mul := fetchedAt (s := s) (index := ⟨134, by rw [Image.arm64_size]; decide⟩)
    (inst := restartMul) loaded running pc (by decide +kernel)
  have evalMul : (program base).evalInst restartMul s = multiplied := by
    change (s.writeReg .W32 .x16 ((0#32 + s.readReg32 .x16 * s.readReg32 .x12).zeroExtend 64)).advancePC = _
    rw [multiplier, BitVec.zero_add]
  rw [evalMul] at mul
  have mulPC : multiplied.pc = base + 540#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let result := hashIndex (s.readReg32 .x16) (s.readReg32 .x6).toNat
  let hashed := (multiplied.writeReg .W32 .x11 (result.zeroExtend 64)).advancePC
  have shr := fetchedAt (s := multiplied) (index := ⟨135, by rw [Image.arm64_size]; decide⟩)
    (inst := restartShift) loaded running mulPC (by decide +kernel)
  have truncate (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by bv_normalize
  have evalShr : (program base).evalInst restartShift multiplied = hashed := by
    have value : multiplied.readReg32 .x16 = product := by
      change (((product.zeroExtend 64).truncate 32).zeroExtend 64).truncate 32 = product
      rw [truncate, truncate]
    change (multiplied.writeReg .W32 .x11 ((shift32
      ((multiplied.readReg32 .x16).zeroExtend 64 |>.truncate 32) .LSR
      ((s.readReg32 .x6).zeroExtend 64 |>.truncate 32 |>.toNat)).zeroExtend 64)).advancePC = _
    rw [value, truncate, truncate]
    simp only [shift32, Nat.mod_eq_of_lt shift]
    rfl
  rw [evalShr] at shr
  have hashedPC : hashed.pc = base + 544#64 := by
    change multiplied.pc + 4#64 = _
    rw [mulPC, BitVec.add_assoc]
    rfl
  let advanced := (hashed.writeReg64 .x10 (s.readReg64 .x10 + 1)).advancePC
  have adv := fetchedAt (s := hashed) (index := ⟨136, by rw [Image.arm64_size]; decide⟩)
    (inst := nextStart) loaded running hashedPC (by decide +kernel)
  have evalAdv : (program base).evalInst nextStart hashed = advanced := by
    have add (x : Addr) : (evalAddSub .W64 .ADD x 1 none).1 = x + 1 := by
      simp only [evalAddSub, AddWithCarry64]
      bv_normalize
    change (hashed.writeReg64 .x10 (evalAddSub .W64 .ADD (s.readReg64 .x10) 1 none).1).advancePC = _
    rw [add]
  rw [evalAdv] at adv
  have advancedPC : advanced.pc = base + 548#64 := by
    change hashed.pc + 4#64 = _
    rw [hashedPC, BitVec.add_assoc]
    rfl
  let finish := advanced.setPC (base + 104#64)
  have jump := fetchedAt (s := advanced) (index := ⟨137, by rw [Image.arm64_size]; decide⟩)
    (inst := restartScan) loaded running advancedPC (by decide +kernel)
  have evalJump : (program base).evalInst restartScan advanced = finish := by
    change advanced.setPC (advanced.pc + (-444#64)) = _
    rw [advancedPC, BitVec.add_assoc]
    rfl
  rw [evalJump] at jump
  refine ⟨finish, .step mul (.step shr (.step adv (.step jump (.refl _)))), rfl, running, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
  change ((result.zeroExtend 64).truncate 32).zeroExtend 64 = result.zeroExtend 64
  rw [truncate]

end Snappy.CompressBlock.ARM64
