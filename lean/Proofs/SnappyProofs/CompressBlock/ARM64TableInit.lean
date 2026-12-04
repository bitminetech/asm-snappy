import SnappyProofs.CompressBlock.ARM64Permissions
import SnappyProofs.CompressBlock.ARM64ProbeFrame

namespace Snappy.CompressBlock.ARM64

open Arm64

private def moveTableBase : Instr := .logicalShift .W64 .ORR .x16 .xzr .x1 .LSL 0
private def calcTableEnd : Instr := .addSubShift .W64 .ADD .x17 .x1 .x7 .LSL 1
private def zeroPair : Instr := .stp .W64 .xzr .xzr (.PostIndex .x16 16)
private def compareTableEnd : Instr := .addSubShift .W64 .SUBS .xzr .x16 .x17 .LSL 0
private def repeatInit : Instr := .bCond .CC (-8)

/-- The table initializer bounds are the scratch base and that address
plus two bytes for every table entry. -/
theorem table_init_setup {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 52#64) :
    ∃ st, CountedSteps base s st 2 ∧ st.pc = base + 60#64 ∧
      st.mem = s.mem ∧ st.status = .Running ∧
      st.readReg64 .x16 = s.readReg64 .x1 ∧
      st.readReg64 .x17 = s.readReg64 .x1 + (s.readReg64 .x7 <<< 1) ∧
      st.readReg64 .x6 = s.readReg64 .x6 ∧ ProbeFrame s st := by
  let start := (s.writeReg64 .x16 (s.readReg64 .x1)).advancePC
  have move := fetchedAt (s := s) (index := ⟨13, by rw [Image.arm64_size]; decide⟩)
    (inst := moveTableBase) loaded running pc (by decide +kernel)
  have moveEval : (program base).evalInst moveTableBase s = start := by
    change (s.writeReg64 .x16 (0#64 ||| (s.readReg64 .x1 <<< 0))).advancePC = _
    simp [start]
  rw [moveEval] at move
  have startPC : start.pc = base + 56#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let finish := (start.writeReg64 .x17 (s.readReg64 .x1 + (s.readReg64 .x7 <<< 1))).advancePC
  have limit := fetchedAt (s := start) (index := ⟨14, by rw [Image.arm64_size]; decide⟩)
    (inst := calcTableEnd) loaded running startPC (by decide +kernel)
  have limitEval : (program base).evalInst calcTableEnd start = finish := by
    have sum (a b : Addr) : (evalAddSub .W64 .ADD a b none).1 = a + b := by
      simp only [evalAddSub, AddWithCarry64]
      bv_normalize
    change (start.writeReg64 .x17 (evalAddSub .W64 .ADD (s.readReg64 .x1)
      (s.readReg64 .x7 <<< 1) none).1).advancePC = _
    rw [sum]
  rw [limitEval] at limit
  have donePC : finish.pc = base + 60#64 := by
    change start.pc + 4#64 = _
    rw [startPC, BitVec.add_assoc]
    rfl
  exact ⟨finish, .step move (.step limit (.refl _)), donePC, rfl, running, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

def zeroPairMemory (mem : Memory) (dst : Addr) : Memory :=
  (mem.write64 dst 0).write64 (dst + 8) 0

/-- One linked initializer iteration clears sixteen scratch bytes,
advances by sixteen, and repeats exactly when the new cursor is below
the end of the table. -/
theorem zero_pair_steps {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 60#64)
    (first : s.mem.canWrite (s.readReg64 .x16) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x16 + 8) 8 = true)
    (code : HasImage base (zeroPairMemory s.mem (s.readReg64 .x16))) :
    ∃ st, CountedSteps base s st 3 ∧ st.mem = zeroPairMemory s.mem (s.readReg64 .x16) ∧
      st.status = .Running ∧ st.readReg64 .x16 = s.readReg64 .x16 + 16 ∧
      st.readReg64 .x17 = s.readReg64 .x17 ∧
      st.pc = (if (s.readReg64 .x16 + 16).toNat < (s.readReg64 .x17).toNat
        then base + 60#64 else base + 72#64) ∧ ProbeFrame s st := by
  let cleared := ((s.setMem (zeroPairMemory s.mem (s.readReg64 .x16))).writeReg64
    .x16 (s.readReg64 .x16 + 16)).advancePC
  have zero := fetchedAt (s := s) (index := ⟨15, by rw [Image.arm64_size]; decide⟩)
    (inst := zeroPair) loaded running pc (by decide +kernel)
  have storeEval : (program base).evalInst zeroPair s = cleared := by
    have firstWrite : s.mem.canWrite (s.readReg64 .x16) 8 = true := first
    have secondWrite : s.mem.canWrite (s.readReg64 .x16 + 8#64) 8 = true := second
    simp [Program.evalInst, zeroPair, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Reg.x16, firstWrite, secondWrite,
      Memory.writeSized, cleared, zeroPairMemory]
    rfl
  rw [storeEval] at zero
  have clearedPC : cleared.pc = base + 64#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  let flags := (evalAddSub .W64 .SUBS (s.readReg64 .x16 + 16)
    (s.readReg64 .x17 <<< 0) none).2.get!
  let compared := (cleared.setPState flags).advancePC
  have compare : FetchedStep base cleared compared :=
    fetchedAt (s := cleared) (index := ⟨16, by rw [Image.arm64_size]; decide⟩)
      (inst := compareTableEnd) code running clearedPC (by decide +kernel)
  have comparedPC : compared.pc = base + 68#64 := by
    change cleared.pc + 4#64 = _
    rw [clearedPC, BitVec.add_assoc]
    rfl
  let nextPC := if (s.readReg64 .x16 + 16).toNat < (s.readReg64 .x17).toNat
    then base + 60#64 else base + 72#64
  let finish := compared.setPC nextPC
  have branch := fetchedAt (s := compared) (index := ⟨17, by rw [Image.arm64_size]; decide⟩)
    (inst := repeatInit) code running comparedPC (by decide +kernel)
  have branchEval : (program base).evalInst repeatInit compared = finish := by
    change (if !flags.c then compared.setPC (compared.pc + (-8#64)) else compared.advancePC) = _
    have carry : flags.c = decide ((s.readReg64 .x17).toNat ≤ (s.readReg64 .x16 + 16).toNat) := by
      dsimp only [flags]
      rw [BitVec.shiftLeft_zero, Snappy.ReadLength.ARM64.compare_carry]
    rw [carry]
    by_cases below : (s.readReg64 .x16 + 16).toNat < (s.readReg64 .x17).toNat
    · rw [decide_eq_false (Nat.not_le_of_gt below), comparedPC, BitVec.add_assoc]
      dsimp only [finish, nextPC]
      rw [ite_eq_left below]
      rfl
    · rw [decide_eq_true (Nat.le_of_not_gt below)]
      have fallthrough : compared.advancePC = compared.setPC (base + 72#64) := by
        change compared.setPC (compared.pc + 4#64) = _
        rw [comparedPC, BitVec.add_assoc]
        rfl
      dsimp only [finish, nextPC]
      rw [ite_eq_right below]
      exact fallthrough
  rw [branchEval] at branch
  exact ⟨finish, .step zero (.step compare (.step branch (.refl _))),
    rfl, running, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩


/-- Exact memory updates from the table clear, in program order. -/
def zeroTableMemory (mem : Memory) (dst : Addr) : Nat → Memory
  | 0 => mem
  | n + 1 => zeroTableMemory (zeroPairMemory mem dst) (dst + 16) n

def TableInitAccess (base : Addr) (mem : Memory) (dst : Addr) : Nat → Prop
  | 0 => HasImage base mem
  | n + 1 => HasImage base mem ∧ mem.canWrite dst 8 = true ∧
    mem.canWrite (dst + 8) 8 = true ∧ TableInitAccess base (zeroPairMemory mem dst) (dst + 16) n

private theorem TableInitAccess.image {base : Addr} {mem : Memory} {dst : Addr} {n : Nat}
    (access : TableInitAccess base mem dst n) : HasImage base mem := by
  cases n with
  | zero => exact access
  | succ => exact access.1

/-- The linked clear loop traverses every sixteen-byte row of the
scratch region, then continues with the hash initialization. -/
theorem zero_table_steps {base : Addr} {s : State} {n : Nat}
    (running : s.status = .Running) (pc : s.pc = base + 60#64)
    (endAddress : (s.readReg64 .x17).toNat = (s.readReg64 .x16).toNat + 16 * (n + 1))
    (access : TableInitAccess base s.mem (s.readReg64 .x16) (n + 1)) :
    ∃ st, CountedSteps base s st (3 * (n + 1)) ∧ st.pc = base + 72#64 ∧
      st.mem = zeroTableMemory s.mem (s.readReg64 .x16) (n + 1) ∧ st.status = .Running ∧
      st.readReg64 .x16 = s.readReg64 .x17 ∧ st.readReg64 .x17 = s.readReg64 .x17 ∧ ProbeFrame s st := by
  induction n generalizing s with
  | zero =>
    obtain ⟨st, trip, memory, live, dest, limit, branched, context⟩ :=
      zero_pair_steps access.1 running pc access.2.1 access.2.2.1
        (TableInitAccess.image access.2.2.2)
    have nextAddr : (s.readReg64 .x16 + 16).toNat = (s.readReg64 .x17).toNat := by
      rw [BitVec.toNat_add]
      have limitFit := (s.readReg64 .x17).isLt
      change ((s.readReg64 .x16).toNat + 16) % 2 ^ 64 = (s.readReg64 .x17).toNat
      omega
    have arrived : st.pc = base + 72#64 := by
      rw [branched, nextAddr]
      simp
    refine ⟨st, trip, arrived, memory, live, ?_, limit, context⟩
    rw [dest]
    exact BitVec.eq_of_toNat_eq nextAddr
  | succ n ih =>
    obtain ⟨st, trip, memory, live, dest, limit, branched, context⟩ :=
      zero_pair_steps access.1 running pc access.2.1 access.2.2.1
        (TableInitAccess.image access.2.2.2)
    have nextAddr : (s.readReg64 .x16 + 16).toNat = (s.readReg64 .x16).toNat + 16 := by
      rw [BitVec.toNat_add]
      have limitFit := (s.readReg64 .x17).isLt
      change ((s.readReg64 .x16).toNat + 16) % 2 ^ 64 = _
      omega
    have repeats : st.pc = base + 60#64 := by
      rw [branched, nextAddr]
      have below : (s.readReg64 .x16).toNat + 16 < (s.readReg64 .x17).toNat := by omega
      rw [ite_eq_left below]
    have restGrant : TableInitAccess base st.mem (st.readReg64 .x16) (n + 1) := by
      rw [memory, dest]
      exact access.2.2.2
    have restEnd : (st.readReg64 .x17).toNat = (st.readReg64 .x16).toNat + 16 * (n + 1) := by
      rw [limit, dest, nextAddr]
      omega
    obtain ⟨final, rest, finalPC, finalMem, finalRun, finalEnd, finalLimit, finalContext⟩ :=
      ih live repeats restEnd restGrant
    refine ⟨final, ?_, finalPC, ?_, finalRun, finalEnd.trans limit, finalLimit.trans limit,
      context.trans finalContext⟩
    · have steps := trip.append rest
      rwa [show 3 * (n + 1 + 1) = 3 + 3 * (n + 1) by omega]
    · rw [finalMem, memory, dest]
      rfl

end Snappy.CompressBlock.ARM64
