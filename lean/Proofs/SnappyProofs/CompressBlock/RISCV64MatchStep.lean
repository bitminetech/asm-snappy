import SnappyProofs.CompressBlock.RISCV64Setup
import SnappyProofs.CompressBlock.RISCV64Trace

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event pcEven_offset containsOffset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 200000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false

@[simp] private theorem reg_changePC (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc} : CPU).reg r = s.reg r := rfl

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

private def matchBound : Site := ⟨412, .base 0x012cff63, .BTYPE (30, .Regidx 18, .Regidx 25, .BGEU)⟩
private def earlierAddress : Site := ⟨416, .base 0x01e482b3, .RTYPE (.Regidx 30, .Regidx 9, .Regidx 5, .ADD)⟩
private def earlierByte : Site := ⟨420, .base 0x0002c303, .LOAD (0, .Regidx 5, .Regidx 6, true, 1)⟩
private def laterAddress : Site := ⟨424, .base 0x019482b3, .RTYPE (.Regidx 25, .Regidx 9, .Regidx 5, .ADD)⟩
private def laterByte : Site := ⟨428, .base 0x0002c383, .LOAD (0, .Regidx 5, .Regidx 7, true, 1)⟩
private def compareByte : Site := ⟨432, .base 0x00731563, .BTYPE (10, .Regidx 7, .Regidx 6, .BNE)⟩
private def incrementEarlier : Site := ⟨436, .compressed 0x0f05, .C_ADDI (1, .Regidx 30)⟩
private def incrementLater : Site := ⟨438, .compressed 0x0c85, .C_ADDI (1, .Regidx 25)⟩
private def extendAgain : Site := ⟨440, .compressed 0xb7d5, .C_J (-14)⟩

private theorem matchBoundRow : siteAt matchBound.offset = some matchBound := rfl
private theorem earlierAddressRow : siteAt earlierAddress.offset = some earlierAddress := rfl
private theorem earlierByteRow : siteAt earlierByte.offset = some earlierByte := rfl
private theorem laterAddressRow : siteAt laterAddress.offset = some laterAddress := rfl
private theorem laterByteRow : siteAt laterByte.offset = some laterByte := rfl
private theorem compareByteRow : siteAt compareByte.offset = some compareByte := rfl
private theorem incrementEarlierRow : siteAt incrementEarlier.offset = some incrementEarlier := rfl
private theorem incrementLaterRow : siteAt incrementLater.offset = some incrementLater := rfl
private theorem extendAgainRow : siteAt extendAgain.offset = some extendAgain := rfl

structure MatchPosition (start : Call) (c : Cursor start) (earlier later : Nat) : Prop where
  pc : c.cpu.pc = start.code + 412#64
  source : c.cpu.reg 9 = start.source
  length : c.cpu.reg 18 = BitVec.ofNat 64 start.input.length
  earlier : c.cpu.reg 30 = BitVec.ofNat 64 earlier
  later : c.cpu.reg 25 = BitVec.ofNat 64 later

def ExtensionKeeps (r : Reg) : Prop := r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 25 ∧ r ≠ 30

private theorem updatePC {s t : CPU} {r : Reg} {value base : Addr} {offset width : Nat}
    (state : t = (s.put r value).advance width) (pc : s.pc = base + BitVec.ofNat 64 offset) :
    t.pc = base + BitVec.ofNat 64 (offset + width) := by
  rw [state, CPU.advance, pc_put, pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

private theorem sourceBorrowed {start : Call} (entry : Entry image start) (index : Nat)
    (within : index < start.input.length) :
    Borrowed start (start.source + BitVec.ofNat 64 index) 1 :=
  .inr (.inl (containsOffset (entry.regions start.inputRegion (by simp))
    (by change index + 1 ≤ start.input.length; omega) (by decide)))

private theorem source_read {start : Call} (c : Cursor start) (entry : Entry image start) {i : Nat}
    (inside : i < start.input.length) :
    c.memory.read8 (start.source + BitVec.ofNat 64 i) =
      start.memory.read8 (start.source + BitVec.ofNat 64 i) := by
  have cell := c.readonlyCell entry (region := start.inputRegion) (by simp)
    (addr := start.source + BitVec.ofNat 64 i)
    (containsOffset (entry.regions start.inputRegion (by simp))
      (by change i + 1 ≤ start.input.length; omega) (by decide))
  simp only [Arm64.Memory.read8, cell]

def extensionCheck (start : Call) : Event := Snappy.ReadLength.RISCV64.site start.code 412 4

def compareEvents (start : Call) (earlier later : Nat) : List Event :=
  [Snappy.ReadLength.RISCV64.site start.code 416 4,
   Snappy.ReadLength.RISCV64.site start.code 420 4
     [⟨.read, start.source + BitVec.ofNat 64 earlier, 1⟩],
   Snappy.ReadLength.RISCV64.site start.code 424 4,
   Snappy.ReadLength.RISCV64.site start.code 428 4
     [⟨.read, start.source + BitVec.ofNat 64 later, 1⟩],
   Snappy.ReadLength.RISCV64.site start.code 432 4]

def incEvents (start : Call) : List Event :=
  [Snappy.ReadLength.RISCV64.site start.code 436 2,
   Snappy.ReadLength.RISCV64.site start.code 438 2,
   Snappy.ReadLength.RISCV64.site start.code 440 2]

def extensionIteration (start : Call) (x y : Nat) : List Event :=
  extensionCheck start ::
    (if y = start.input.length then []
     else compareEvents start x y ++
       if start.memory.read8 (start.source + BitVec.ofNat 64 x) =
         start.memory.read8 (start.source + BitVec.ofNat 64 y) then incEvents start else [])

structure MatchStep (start : Call) (before after : Cursor start) (x y : Nat) (trace : List Event) : Prop where
  path : Path image start.code trace before.machine after.machine
  steps : trace.length ≤ 9
  unchanged : ∀ r, ExtensionKeeps r → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory
  acquired : ∀ past, OwnsEvents (fun loc => Borrowed start loc 1) past trace
  planned : trace = extensionIteration start x y

private theorem iteration_ownership (start : Call) (entry : Entry image start) (x y : Nat)
    (insideX : x < start.input.length) (insideY : y < start.input.length) (again : Bool) (past : List Event) :
    OwnsEvents (fun loc => Borrowed start loc 1) past
      (extensionCheck start :: compareEvents start x y ++ if again then incEvents start else []) := by
  apply OwnsEvents.noWritesNeeded
  intro event listed op member read lane fit
  have first := sourceBorrowed entry x insideX
  have second := sourceBorrowed entry y insideY
  have onlyX {op : Snappy.ReadLength.RISCV64.Access}
      (data : op ∈ [⟨.read, start.source + BitVec.ofNat 64 x, 1⟩])
      (fits : lane < op.size) : Borrowed start (op.address + BitVec.ofNat 64 lane) 1 := by
    obtain rfl := List.mem_singleton.mp data
    have equal : lane = 0 := by change lane < 1 at fits; omega
    subst lane
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using first
  have onlyY {op : Snappy.ReadLength.RISCV64.Access}
      (data : op ∈ [⟨.read, start.source + BitVec.ofNat 64 y, 1⟩])
      (fits : lane < op.size) : Borrowed start (op.address + BitVec.ofNat 64 lane) 1 := by
    obtain rfl := List.mem_singleton.mp data
    have equal : lane = 0 := by change lane < 1 at fits; omega
    subst lane
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using second
  cases again
  · simp only [extensionCheck, compareEvents, Bool.false_eq_true, ite_false, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact onlyX (read_in_data member read) fit
      | exact onlyY (read_in_data member read) fit
      | exact (List.not_mem_nil (read_in_data member read)).elim
  · simp only [extensionCheck, compareEvents, incEvents, ite_true, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact onlyX (read_in_data member read) fit
      | exact onlyY (read_in_data member read) fit
      | exact (List.not_mem_nil (read_in_data member read)).elim

private theorem compareOwned {start : Call} (entry : Entry image start) (x y : Nat)
    (insideX : x < start.input.length) (insideY : y < start.input.length) (again : Bool) (past : List Event) :
    OwnsEvents (fun loc => Borrowed start loc 1) past
      (extensionCheck start :: (compareEvents start x y ++ (if again then incEvents start else []))) :=
  iteration_ownership start entry x y insideX insideY again past

private theorem jumpMatchLoop {start : Call} (entry : Entry image start) (i : Cursor start)
    (iPC : i.cpu.pc = start.code + 440#64) :
    ∃ after : Cursor start, Path image start.code [Snappy.ReadLength.RISCV64.site start.code 440 2]
        i.machine after.machine ∧ after.cpu.pc = start.code + 412#64 ∧
      (∀ r, after.cpu.reg r = i.cpu.reg r) ∧ after.memory = i.memory := by
  have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
  have returnPC : i.cpu.pc + (jumpImmediate (-14)).signExtend 64 = start.code + 412#64 := by
    rw [iPC]
    change start.code + 440#64 + (-28#64) = _
    rw [BitVec.add_assoc]
    rfl
  have iAlign : Sail.BitVec.access (i.cpu.pc + (jumpImmediate (-14)).signExtend 64) 0 = 0#1 := by
    rw [returnPC]
    apply pcEven_offset even
    decide
  obtain ⟨after, p8, afterCPU, afterMem⟩ := i.jump entry (site := extendAgain) extendAgainRow iPC (-14) ⟨rfl, rfl⟩ iAlign
  have event8 : observed i.cpu extendAgain = Snappy.ReadLength.RISCV64.site start.code 440 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [iPC]
    rfl
  refine ⟨after, .next (event8 ▸ p8) (.done _), ?_, ?_, afterMem⟩
  · rw [afterCPU]; exact returnPC
  · intro r; exact (congrArg (fun s : CPU => s.reg r) afterCPU).trans (reg_changePC _ _ _)

private theorem advanceMatch {start : Call} (entry : Entry image start) (g : Cursor start)
    (gPC : g.cpu.pc = start.code + 436#64) :
    ∃ after : Cursor start, Path image start.code (incEvents start) g.machine after.machine ∧
      after.cpu.pc = start.code + 412#64 ∧
      after.cpu.reg 30 = g.cpu.reg 30 + 1#64 ∧ after.cpu.reg 25 = g.cpu.reg 25 + 1#64 ∧
      (∀ r, r ≠ 25 → r ≠ 30 → after.cpu.reg r = g.cpu.reg r) ∧ after.memory = g.memory := by
  obtain ⟨h, p6, hCPU, hMem⟩ := g.regStep entry (site := incrementEarlier) incrementEarlierRow gPC
    (retire_C_ADDI_exact _ _ g.registers 30 1)
  have hPC : h.cpu.pc = start.code + 438#64 := updatePC (offset := 436) hCPU gPC
  obtain ⟨i, p7, iCPU, iMem⟩ := h.regStep entry (site := incrementLater) incrementLaterRow hPC
    (retire_C_ADDI_exact _ _ h.registers 25 1)
  have iPC : i.cpu.pc = start.code + 440#64 := updatePC (offset := 438) iCPU hPC
  obtain ⟨after, jump, finalPC, jumpRegs, afterMem⟩ := jumpMatchLoop entry i iPC
  have event6 : observed g.cpu incrementEarlier = Snappy.ReadLength.RISCV64.site start.code 436 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [gPC]
    rfl
  have event7 : observed h.cpu incrementLater = Snappy.ReadLength.RISCV64.site start.code 438 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [hPC]
    rfl
  have rest : Path image start.code (incEvents start) g.machine after.machine :=
    .next (event6 ▸ p6) (.next (event7 ▸ p7) jump)
  refine ⟨after, rest, finalPC, ?_, ?_, ?_, afterMem.trans (iMem.trans hMem)⟩
  · rw [jumpRegs]
    simp [iCPU, hCPU, reg_put]
  · rw [jumpRegs]
    simp [iCPU, hCPU, reg_put]
  · intro r p25 p30
    by_cases zero : r = (0 : Reg)
    · subst r; rw [reg_zero, reg_zero]
    · simp only [jumpRegs, iCPU, hCPU, reg_advance, reg_put, ite_eq_right zero,
        ite_eq_right p25, ite_eq_right p30]

theorem matchStep {start : Call} (entry : Entry image start) (a : Cursor start)
    (x y : Nat) (positions : MatchPosition start a x y) (order : x < y) (fits : y ≤ start.input.length) :
    ∃ after : Cursor start, ∃ trace, MatchStep start a after x y trace ∧
      ((after.cpu.pc = start.code + 442#64 ∧ after.cpu.reg 25 = BitVec.ofNat 64 y ∧
          (y = start.input.length ∨ start.memory.read8 (start.source + BitVec.ofNat 64 x) ≠
            start.memory.read8 (start.source + BitVec.ofNat 64 y))) ∨
        (MatchPosition start after (x + 1) (y + 1) ∧ y < start.input.length ∧
          start.memory.read8 (start.source + BitVec.ofNat 64 x) =
            start.memory.read8 (start.source + BitVec.ofNat 64 y))) := by
  have span := entry.count
  have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
  have exit : Sail.BitVec.access (start.code + 442#64) 0 = 0#1 := by apply pcEven_offset even; decide
  have boundPC : a.cpu.pc + (30 : BitVec 13).signExtend 64 = start.code + 442#64 := by
    rw [positions.pc]
    change start.code + 412#64 + 30#64 = _
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨b, p0, bCPU, bMem⟩ := a.branch entry (site := matchBound) matchBoundRow positions.pc 25 18 30 .BGEU
    ⟨rfl, rfl⟩ (by rw [boundPC]; exact exit)
  have stopped : branchTaken .BGEU (a.cpu.reg 25) (a.cpu.reg 18) = decide (start.input.length ≤ y) := by
    rw [branchTaken, positions.later, positions.length]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : y < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : start.input.length < 2 ^ 64)]
  have held (r : Reg) : b.cpu.reg r = a.cpu.reg r := by rw [bCPU, reg_changePC]
  have event0 : observed a.cpu matchBound = extensionCheck start := by
    unfold observed extensionCheck Snappy.ReadLength.RISCV64.site
    rw [positions.pc]
    rfl
  by_cases completed : start.input.length ≤ y
  · have done : b.cpu.pc = start.code + 442#64 := by rw [bCPU, stopped, decide_eq_true completed]; exact boundPC
    have taken : Path image start.code [extensionCheck start] a.machine b.machine :=
      .next (event0 ▸ p0) (.done _)
    refine ⟨b, _, ⟨taken, by simp, fun r _ => held r, bMem, ?_,
      by simp [extensionIteration, show y = start.input.length by omega]⟩,
      .inl ⟨done, (held 25).trans positions.later, .inl (by omega)⟩⟩
    intro past
    apply OwnsEvents.noWritesNeeded
    intro event member op found read lane fit
    obtain rfl := List.mem_singleton.mp member
    exact (List.not_mem_nil (read_in_data found read)).elim
  · have bPC : b.cpu.pc = start.code + 416#64 := by
      rw [bCPU, stopped, decide_eq_false completed]
      simp only [Bool.false_eq_true, ↓reduceIte, CPU.advance, positions.pc, BitVec.add_assoc]
      rfl
    have previous : RegisterRetires b.machine 4 earlierAddress.instruction
        ((b.cpu.put 5 (b.cpu.reg 9 + b.cpu.reg 30)).advance 4) := by
      apply retire_register_write _ _ b.registers
      exact run_RTYPE _ _ (b.registers.next (b.cpu.advance 4).pc) 5 9 30 .ADD
    obtain ⟨c, p1, cCPU, cMem⟩ := b.regStep entry (site := earlierAddress) earlierAddressRow bPC previous
    have cPC : c.cpu.pc = start.code + 420#64 := updatePC (offset := 416) cCPU bPC
    have oldAddr : c.cpu.reg 5 + (0 : BitVec 12).signExtend 64 = start.source + BitVec.ofNat 64 x := by
      have origin : a.cpu.reg 9#5 = start.source := positions.source
      have older : a.cpu.reg 30#5 = BitVec.ofNat 64 x := positions.earlier
      simp [cCPU, reg_put, held, origin, older]
    have oldRead : Readable start (c.cpu.reg 5 + (0 : BitVec 12).signExtend 64) 1 := by
      rw [oldAddr]
      exact .inl (sourceBorrowed entry x (by omega))
    obtain ⟨d, p2, dCPU, dMem⟩ := c.load8 entry (site := earlierByte) earlierByteRow cPC 5 6 0 ⟨rfl, rfl⟩ oldRead
    have dPC : d.cpu.pc = start.code + 424#64 := updatePC (offset := 420) dCPU cPC
    have newer : RegisterRetires d.machine 4 laterAddress.instruction
        ((d.cpu.put 5 (d.cpu.reg 9 + d.cpu.reg 25)).advance 4) := by
      apply retire_register_write _ _ d.registers
      exact run_RTYPE _ _ (d.registers.next (d.cpu.advance 4).pc) 5 9 25 .ADD
    obtain ⟨e, p3, eCPU, eMem⟩ := d.regStep entry (site := laterAddress) laterAddressRow dPC newer
    have ePC : e.cpu.pc = start.code + 428#64 := updatePC (offset := 424) eCPU dPC
    have newAddr : e.cpu.reg 5 + (0 : BitVec 12).signExtend 64 = start.source + BitVec.ofNat 64 y := by
      have origin : a.cpu.reg 9#5 = start.source := positions.source
      have current : a.cpu.reg 25#5 = BitVec.ofNat 64 y := positions.later
      simp [eCPU, dCPU, cCPU, reg_put, held, origin, current]
    have newRead : Readable start (e.cpu.reg 5 + (0 : BitVec 12).signExtend 64) 1 := by
      rw [newAddr]
      exact .inl (sourceBorrowed entry y (by omega))
    obtain ⟨f, p4, fCPU, fMem⟩ := e.load8 entry (site := laterByte) laterByteRow ePC 5 7 0 ⟨rfl, rfl⟩ newRead
    have fPC : f.cpu.pc = start.code + 432#64 := updatePC (offset := 428) fCPU ePC
    have comparePC : f.cpu.pc + (10 : BitVec 13).signExtend 64 = start.code + 442#64 := by
      rw [fPC]
      change start.code + 432#64 + 10#64 = _
      rw [BitVec.add_assoc]
      rfl
    obtain ⟨g, p5, gCPU, gMem⟩ := f.branch entry (site := compareByte) compareByteRow fPC 6 7 10 .BNE
      ⟨rfl, rfl⟩ (by rw [comparePC]; exact exit)
    have gHeld (r : Reg) : g.cpu.reg r = f.cpu.reg r := by rw [gCPU, reg_changePC]
    have previousByte : f.cpu.reg 6 =
        (start.memory.read8 (start.source + BitVec.ofNat 64 x)).zeroExtend 64 := by
      have accessed : c.memory.read8 (c.cpu.reg 5 + (0 : BitVec 12).signExtend 64) =
          start.memory.read8 (start.source + BitVec.ofNat 64 x) := by
        rw [oldAddr]
        exact source_read c entry (by omega)
      have norm : c.memory.read8 (c.cpu.reg 5#5) =
          start.memory.read8 (start.source + BitVec.ofNat 64 x) := by simpa using accessed
      simp [fCPU, eCPU, dCPU, reg_put, norm]
    have currentByte : f.cpu.reg 7 =
        (start.memory.read8 (start.source + BitVec.ofNat 64 y)).zeroExtend 64 := by
      have accessed : e.memory.read8 (e.cpu.reg 5 + (0 : BitVec 12).signExtend 64) =
          start.memory.read8 (start.source + BitVec.ofNat 64 y) := by
        rw [newAddr]
        exact source_read e entry (by omega)
      have norm : e.memory.read8 (e.cpu.reg 5#5) =
          start.memory.read8 (start.source + BitVec.ofNat 64 y) := by simpa using accessed
      simp [fCPU, reg_put, norm]
    have event1 : observed b.cpu earlierAddress = Snappy.ReadLength.RISCV64.site start.code 416 4 := by
      unfold observed Snappy.ReadLength.RISCV64.site
      rw [bPC]
      rfl
    have event2 : observed c.cpu earlierByte = Snappy.ReadLength.RISCV64.site start.code 420 4
        [⟨.read, start.source + BitVec.ofNat 64 x, 1⟩] := by
      change Snappy.ReadLength.RISCV64.instructionFetch c.cpu.pc 4 ++
        [⟨.read, c.cpu.reg 5 + (0 : BitVec 12).signExtend 64, 1⟩] = _
      rw [cPC, oldAddr]
      rfl
    have event3 : observed d.cpu laterAddress = Snappy.ReadLength.RISCV64.site start.code 424 4 := by
      unfold observed Snappy.ReadLength.RISCV64.site
      rw [dPC]
      rfl
    have event4 : observed e.cpu laterByte = Snappy.ReadLength.RISCV64.site start.code 428 4
        [⟨.read, start.source + BitVec.ofNat 64 y, 1⟩] := by
      change Snappy.ReadLength.RISCV64.instructionFetch e.cpu.pc 4 ++
        [⟨.read, e.cpu.reg 5 + (0 : BitVec 12).signExtend 64, 1⟩] = _
      rw [ePC, newAddr]
      rfl
    have event5 : observed f.cpu compareByte = Snappy.ReadLength.RISCV64.site start.code 432 4 := by
      unfold observed Snappy.ReadLength.RISCV64.site
      rw [fPC]
      rfl
    have equalMemory : g.memory = a.memory := gMem.trans (fMem.trans (eMem.trans (dMem.trans (cMem.trans bMem))))
    have sameRegisters (r : Reg) (n5 : r ≠ 5) (n6 : r ≠ 6) (n7 : r ≠ 7) :
        g.cpu.reg r = a.cpu.reg r := by
      by_cases zero : r = (0 : Reg)
      · subst r; rw [reg_zero, reg_zero]
      · simp only [gHeld, fCPU, eCPU, dCPU, cCPU, reg_advance, reg_put, ite_eq_right zero,
          ite_eq_right n5, ite_eq_right n6, ite_eq_right n7, held]
    have before : Path image start.code (extensionCheck start :: compareEvents start x y) a.machine g.machine :=
      .next (event0 ▸ p0) (.next (event1 ▸ p1) (.next (event2 ▸ p2) (.next (event3 ▸ p3)
        (.next (event4 ▸ p4) (.next (event5 ▸ p5) (.done _))))))
    by_cases matched : start.memory.read8 (start.source + BitVec.ofNat 64 x) =
        start.memory.read8 (start.source + BitVec.ofNat 64 y)
    · have agrees : branchTaken .BNE (f.cpu.reg 6) (f.cpu.reg 7) = false := by
        rw [previousByte, currentByte, matched]
        simp [branchTaken]
      have gPC : g.cpu.pc = start.code + 436#64 := by
        rw [gCPU, agrees]
        simp only [Bool.false_eq_true, ↓reduceIte, CPU.advance, fPC, BitVec.add_assoc]
        rfl
      obtain ⟨after, rest, nextPC, nextX, nextY, finalKept, finalMem⟩ := advanceMatch entry g gPC
      have kept (r : Reg) (select : ExtensionKeeps r) : after.cpu.reg r = a.cpu.reg r := by
        obtain ⟨p5, p6, p7, p25, p30⟩ := select
        exact (finalKept r p25 p30).trans (sameRegisters r p5 p6 p7)
      refine ⟨after, _, ⟨Path.append before rest, by simp [compareEvents, incEvents], kept,
        finalMem.trans equalMemory, ?_,
        by simp [extensionIteration, show y ≠ start.input.length by omega, matched]⟩,
        .inr ⟨⟨nextPC, ?_, ?_, ?_, ?_⟩, by omega, matched⟩⟩
      · intro past
        exact compareOwned entry x y (by omega) (by omega) true past
      · exact (kept 9 (by unfold ExtensionKeeps; decide)).trans positions.source
      · exact (kept 18 (by unfold ExtensionKeeps; decide)).trans positions.length
      · rw [nextX, sameRegisters 30 (by decide) (by decide) (by decide), positions.earlier]
        exact BitVec.ofNat_add_ofNat _ _
      · rw [nextY, sameRegisters 25 (by decide) (by decide) (by decide), positions.later]
        exact BitVec.ofNat_add_ofNat _ _
    · have differs : branchTaken .BNE (f.cpu.reg 6) (f.cpu.reg 7) = true := by
        rw [previousByte, currentByte, branchTaken]
        have words : (start.memory.read8 (start.source + BitVec.ofNat 64 x)).zeroExtend 64 ≠
            (start.memory.read8 (start.source + BitVec.ofNat 64 y)).zeroExtend 64 := by
          intro equal
          apply matched
          have low := congrArg (fun w : Addr => w.setWidth 8) equal
          simpa using low
        simpa using words
      have done : g.cpu.pc = start.code + 442#64 := by rw [gCPU, differs]; exact comparePC
      refine ⟨g, _, ⟨before, by simp [compareEvents], ?_, equalMemory, ?_,
        by simp [extensionIteration, show y ≠ start.input.length by omega, matched]⟩,
        .inl ⟨done, ?_, .inr matched⟩⟩
      · intro r kept
        exact sameRegisters r kept.1 kept.2.1 kept.2.2.1
      · intro past
        simpa using compareOwned entry x y (by omega) (by omega) false past
      · exact (sameRegisters 25 (by decide) (by decide) (by decide)).trans positions.later

end Snappy.CompressBlock.RISCV64
