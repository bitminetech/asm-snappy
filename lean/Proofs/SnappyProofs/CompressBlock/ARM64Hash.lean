import SnappyProofs.CompressBlock.ARM64ProbeFrame
import SnappyProofs.CompressBlock.TableCapacity

namespace Snappy.CompressBlock.ARM64

open Arm64

private def multiplierLow : Instr := .moveWide .W32 .MOVZ .x12 0xa7bd 0
private def multiplierHigh : Instr := .moveWide .W32 .MOVK .x12 0x1e35 16
private def inputLimit : Instr := .addSubImm .W64 .SUB .x8 .x4 15 false
private def clearLiteralStart : Instr := .moveWide .W64 .MOVZ .x9 0 0
private def firstPosition : Instr := .moveWide .W64 .MOVZ .x10 1 0
private def firstWord : Instr := .ldr .W32 .W32 false .x16 (.UnscaledOffset .x3 1)
private def firstMul : Instr := .dataProc3 .W32 .MADD .x16 .x16 .x12 .xzr
private def firstShift : Instr := .dataProc2 .W32 .LSRV .x11 .x16 .x6

def hashMultiplier : BitVec 32 := 0x1e35a7bd

def hashIndex (input : BitVec 32) (shift : Nat) : BitVec 32 :=
  (input * hashMultiplier) >>> shift

theorem hashIndex_bounded (word : BitVec 32) {level : Nat} (fits : level ≤ 6) :
    (hashIndex word (tableShift level)).toNat < tableCapacity level :=
  tableIndex_in_bounds (word * hashMultiplier) fits

/-- Set the hash multiplier and the scan positions before the first
word load. The remaining permitted scan is bounded by length minus 15. -/
theorem hash_setup {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 72#64) :
    ∃ st, CountedSteps base s st 5 ∧ st.pc = base + 92#64 ∧ st.mem = s.mem ∧
      st.status = .Running ∧ st.readReg64 .x8 = s.readReg64 .x4 - 15 ∧
      st.readReg64 .x9 = 0 ∧ st.readReg64 .x10 = 1 ∧
      st.readReg32 .x12 = hashMultiplier ∧ SpanFrame s st ∧ st.readReg64 .x6 = s.readReg64 .x6 := by
  let low := (s.writeReg .W32 .x12 0xa7bd).advancePC
  have lowStep : FetchedStep base s low :=
    fetchedAt (s := s) (index := ⟨18, by rw [Image.arm64_size]; decide⟩)
      (inst := multiplierLow) loaded running pc (by decide +kernel)
  have lowPC : low.pc = base + 76#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let high := (low.writeReg .W32 .x12 (hashMultiplier.zeroExtend 64)).advancePC
  have highStep := fetchedAt (s := low) (index := ⟨19, by rw [Image.arm64_size]; decide⟩)
    (inst := multiplierHigh) loaded running lowPC (by decide +kernel)
  have highEval : (program base).evalInst multiplierHigh low = high := by
    have old : low.readReg .W32 .x12 = 0xa7bd#64 := rfl
    have merged : (0xa7bd#64 &&& ~~~(0xffff#64 <<< 16)) ||| (0x1e35#64 <<< 16) =
        hashMultiplier.zeroExtend 64 := by decide +kernel
    change (low.writeReg .W32 .x12
      ((low.readReg .W32 .x12 &&& ~~~(0xffff#64 <<< 16)) ||| (0x1e35#64 <<< 16))).advancePC = _
    rw [old, merged]
  rw [highEval] at highStep
  have highPC : high.pc = base + 80#64 := by
    change low.pc + 4#64 = _
    rw [lowPC, BitVec.add_assoc]
    rfl
  let bounded := (high.writeReg64 .x8 (s.readReg64 .x4 - 15)).advancePC
  have boundStep := fetchedAt (s := high) (index := ⟨20, by rw [Image.arm64_size]; decide⟩)
    (inst := inputLimit) loaded running highPC (by decide +kernel)
  have boundEval : (program base).evalInst inputLimit high = bounded := by
    have subtract (x : Addr) : (evalAddSub .W64 .SUB x 15 none).1 = x - 15 := by
      simp only [evalAddSub, AddWithCarry64]
      bv_normalize
    change (high.writeReg64 .x8 (evalAddSub .W64 .SUB (s.readReg64 .x4) 15 none).1).advancePC = _
    rw [subtract]
  rw [boundEval] at boundStep
  have boundedPC : bounded.pc = base + 84#64 := by
    change high.pc + 4#64 = _
    rw [highPC, BitVec.add_assoc]
    rfl
  let cleared := (bounded.writeReg64 .x9 0).advancePC
  have clearStep : FetchedStep base bounded cleared :=
    fetchedAt (s := bounded) (index := ⟨21, by rw [Image.arm64_size]; decide⟩)
      (inst := clearLiteralStart) loaded running boundedPC (by decide +kernel)
  have clearedPC : cleared.pc = base + 88#64 := by
    change bounded.pc + 4#64 = _
    rw [boundedPC, BitVec.add_assoc]
    rfl
  let finish := (cleared.writeReg64 .x10 1).advancePC
  have setPosition : FetchedStep base cleared finish :=
    fetchedAt (s := cleared) (index := ⟨22, by rw [Image.arm64_size]; decide⟩)
      (inst := firstPosition) loaded running clearedPC (by decide +kernel)
  have finishPC : finish.pc = base + 92#64 := by
    change cleared.pc + 4#64 = _
    rw [clearedPC, BitVec.add_assoc]
    rfl
  exact ⟨finish, .step lowStep (.step highStep (.step boundStep (.step clearStep (.step setPosition (.refl _))))),
    finishPC, rfl, running, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩



private theorem hash_steps {base : Addr} {s : State} {read mul shiftSite : Fin Image.arm64Words.length}
    {loadInst : Instr} (data : BitVec 32)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (readPC : s.pc = base + BitVec.ofNat 64 (4 * read.val))
    (mulPC : s.pc + 4#64 = base + BitVec.ofNat 64 (4 * mul.val))
    (shiftPC : s.pc + 8#64 = base + BitVec.ofNat 64 (4 * shiftSite.val))
    (readDecode : decode Image.arm64Words[read] = some loadInst)
    (mulDecode : decode Image.arm64Words[mul] = some firstMul)
    (shiftDecode : decode Image.arm64Words[shiftSite] = some firstShift)
    (loadEval : (program base).evalInst loadInst s = (s.writeReg .W32 .x16 (data.zeroExtend 64)).advancePC)
    (multiplier : s.readReg32 .x12 = hashMultiplier)
    (shift : (s.readReg32 .x6).toNat < 32) :
    ∃ st, CountedSteps base s st 3 ∧ st.pc = s.pc + 12#64 ∧ st.mem = s.mem ∧
      st.status = .Running ∧ st.readReg64 .x11 = (hashIndex data (s.readReg32 .x6).toNat).zeroExtend 64 ∧
      st.readReg64 .x10 = s.readReg64 .x10 ∧ st.readReg64 .x13 = s.readReg64 .x13 ∧
      st.readReg64 .x14 = s.readReg64 .x14 ∧ st.readReg64 .x15 = s.readReg64 .x15 ∧ ProbeFrame s st := by
  let loadedWord := (s.writeReg .W32 .x16 (data.zeroExtend 64)).advancePC
  have load := fetchedAt (index := read) loaded running readPC readDecode
  rw [loadEval] at load
  let product := data * hashMultiplier
  let multiplied := (loadedWord.writeReg .W32 .x16 (product.zeroExtend 64)).advancePC
  have multiply := fetchedAt (s := loadedWord) (index := mul) loaded running mulPC mulDecode
  have getWord : loadedWord.readReg32 .x16 = data := by
    change (((data.zeroExtend 64).truncate 32).zeroExtend 64).truncate 32 = data
    bv_normalize
  have mulEval : (program base).evalInst firstMul loadedWord = multiplied := by
    have factor : loadedWord.readReg32 .x12 = hashMultiplier := multiplier
    change (loadedWord.writeReg .W32 .x16
      ((0#32 + loadedWord.readReg32 .x16 * loadedWord.readReg32 .x12).zeroExtend 64)).advancePC = _
    rw [getWord, factor, BitVec.zero_add]
  rw [mulEval] at multiply
  have productPC : multiplied.pc = base + BitVec.ofNat 64 (4 * shiftSite.val) := by
    change s.pc + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    exact shiftPC
  let finish := (multiplied.writeReg .W32 .x11
    ((hashIndex data (s.readReg32 .x6).toNat).zeroExtend 64)).advancePC
  have shiftStep := fetchedAt (s := multiplied) (index := shiftSite) loaded running productPC shiftDecode
  have shiftEval : (program base).evalInst firstShift multiplied = finish := by
    have productValue : multiplied.readReg32 .x16 = product := by
      change (((product.zeroExtend 64).truncate 32).zeroExtend 64).truncate 32 = product
      bv_normalize
    change (multiplied.writeReg .W32 .x11
      ((shift32 ((multiplied.readReg32 .x16).zeroExtend 64 |>.truncate 32)
        .LSR ((s.readReg32 .x6).zeroExtend 64 |>.truncate 32 |>.toNat)).zeroExtend 64)).advancePC = _
    have trunc (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by bv_normalize
    rw [productValue, trunc, trunc]
    simp only [shift32, Nat.mod_eq_of_lt shift]
    rfl
  rw [shiftEval] at shiftStep
  have finishPC : finish.pc = s.pc + 12#64 := by
    change s.pc + 4#64 + 4#64 + 4#64 = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  refine ⟨finish, .step load (.step multiply (.step shiftStep (.refl _))), finishPC, rfl, running, ?_, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  let x := hashIndex data (s.readReg32 .x6).toNat
  change ((x.zeroExtend 64).truncate 32).zeroExtend 64 = x.zeroExtend 64
  bv_normalize

/-- The first table lookup index comes from the actual unaligned
four-byte load, 32-bit multiply, and variable right shift. -/
theorem first_hash_steps {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 92#64)
    (readable : s.mem.canRead (s.readReg64 .x3 + 1#64) 4 = true)
    (multiplier : s.readReg32 .x12 = hashMultiplier)
    (shift : (s.readReg32 .x6).toNat < 32) :
    ∃ st, CountedSteps base s st 3 ∧ st.pc = base + 104#64 ∧ st.mem = s.mem ∧
      st.status = .Running ∧
      st.readReg64 .x11 = (hashIndex (s.mem.read32 (s.readReg64 .x3 + 1#64))
        (s.readReg32 .x6).toNat).zeroExtend 64 ∧
      st.readReg64 .x10 = s.readReg64 .x10 ∧ ProbeFrame s st := by
  let data := s.mem.read32 (s.readReg64 .x3 + 1#64)
  have loadEval : (program base).evalInst firstWord s =
      (s.writeReg .W32 .x16 (data.zeroExtend 64)).advancePC := by
    simp [Program.evalInst, firstWord, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Reg.x3, readable, Memory.readSized, data]
  obtain ⟨st, steps, finalPC, mem, live, result, current, _, _, _, frame⟩ := hash_steps
    (read := ⟨23, by rw [Image.arm64_size]; decide⟩)
    (mul := ⟨24, by rw [Image.arm64_size]; decide⟩)
    (shiftSite := ⟨25, by rw [Image.arm64_size]; decide⟩)
    data loaded running pc (by rw [pc, BitVec.add_assoc]; rfl)
    (by rw [pc, BitVec.add_assoc]; rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) loadEval multiplier shift
  have reached : st.pc = base + 104#64 := by
    rw [finalPC, pc, BitVec.add_assoc]
    rfl
  exact ⟨st, steps, reached, mem, live, result, current, frame⟩

private def nextWord : Instr := .ldr .W32 .W32 false .x16 (.RegOffset .x3 .x14 .UXTX 0)

/-- After updating the candidate slot, the search computes the hash of
the next probe before comparing its current candidate. -/
theorem next_hash_steps {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 144#64)
    (readable : s.mem.canRead (s.readReg64 .x3 + s.readReg64 .x14) 4 = true)
    (multiplier : s.readReg32 .x12 = hashMultiplier)
    (shift : (s.readReg32 .x6).toNat < 32) :
    ∃ st, CountedSteps base s st 3 ∧ st.pc = base + 156#64 ∧ st.mem = s.mem ∧
      st.status = .Running ∧
      st.readReg64 .x11 = (hashIndex (s.mem.read32 (s.readReg64 .x3 + s.readReg64 .x14))
        (s.readReg32 .x6).toNat).zeroExtend 64 ∧
      st.readReg64 .x10 = s.readReg64 .x10 ∧ st.readReg64 .x13 = s.readReg64 .x13 ∧
      st.readReg64 .x14 = s.readReg64 .x14 ∧ st.readReg64 .x15 = s.readReg64 .x15 ∧ ProbeFrame s st := by
  let data := s.mem.read32 (s.readReg64 .x3 + s.readReg64 .x14)
  have loadEval : (program base).evalInst nextWord s =
      (s.writeReg .W32 .x16 (data.zeroExtend 64)).advancePC := by
    have readAt : s.mem.canRead (s.readReg64 (.gpr 3#5) + s.readReg64 .x14) 4 = true := readable
    simp [Program.evalInst, nextWord, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, extendVal, MemWidth.bytes, Reg.x3, readAt, Memory.readSized, data]
  obtain ⟨st, steps, finalPC, mem, live, result, cur, skip, next, prev, frame⟩ := hash_steps
    (read := ⟨36, by rw [Image.arm64_size]; decide⟩)
    (mul := ⟨37, by rw [Image.arm64_size]; decide⟩)
    (shiftSite := ⟨38, by rw [Image.arm64_size]; decide⟩)
    data loaded running pc (by rw [pc, BitVec.add_assoc]; rfl)
    (by rw [pc, BitVec.add_assoc]; rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) loadEval multiplier shift
  have reached : st.pc = base + 156#64 := by
    rw [finalPC, pc, BitVec.add_assoc]
    rfl
  exact ⟨st, steps, reached, mem, live, result, cur, skip, next, prev, frame⟩

end Snappy.CompressBlock.ARM64
