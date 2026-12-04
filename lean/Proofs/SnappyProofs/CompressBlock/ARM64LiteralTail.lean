import SnappyProofs.CompressBlock.ARM64LiteralSites

namespace Snappy.CompressBlock.ARM64

open Arm64

private def branchLiteralDone : Instr := .cbz .W64 false .x16 0x14
private def loadLiteralByte : Instr := .ldr .W32 .B8 false .x0 (.PostIndex .x17 1)
private def storeLiteralByte : Instr := .str .B8 .x0 (.PostIndex .x5 1)
private def decLiteralCount : Instr := .addSubImm .W64 .SUB .x16 .x16 1 false
private def jumpLiteralTail : Instr := .b (-16)

def copyTailByte (s : State) : Memory :=
  s.mem.write8 (s.readReg64 .x5) (s.mem.read8 (s.readReg64 .x17))

/-- One nonempty byte-tail iteration reads and writes exactly one byte,
then increments the source and destination and decrements the remainder. -/
theorem tail_byte_steps {base : Addr} {site : LiteralSite} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = site.pc base 24)
    (positive : s.readReg64 .x16 ≠ 0)
    (readable : s.mem.canRead (s.readReg64 .x17) 1 = true)
    (writable : s.mem.canWrite (s.readReg64 .x5) 1 = true)
    (code : HasImage base (copyTailByte s)) :
    ∃ st, CountedEmitSteps base s st 5 ∧ st.pc = s.pc ∧ st.mem = copyTailByte s ∧
      st.readReg64 .x17 = s.readReg64 .x17 + 1 ∧ st.readReg64 .x5 = s.readReg64 .x5 + 1 ∧
      st.readReg64 .x16 = s.readReg64 .x16 - 1 ∧ st.status = .Running ∧ ReturnContext s st := by
  let ready := s.advancePC
  have guard := literal_site_step (s := s) (site := site) (i := ⟨24, by decide⟩)
    (inst := branchLiteralDone) loaded running pc (by decide +kernel)
  have evalGuard : (program base).evalInst branchLiteralDone s = ready := by
    change (if s.readReg64 .x16 == 0 then s.setPC (s.pc + 0x14#64) else s.advancePC) = _
    rw [beq_eq_false_iff_ne.mpr positive]
    rfl
  rw [evalGuard] at guard
  have readyPC : ready.pc = site.pc base 25 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact site.move_pc base (by decide +kernel)
  let inputAddr := s.readReg64 .x17
  let value := s.mem.read8 inputAddr
  let loadedByte := ((ready.writeReg64 .x17 (inputAddr + 1)).writeReg
    .W32 .x0 (value.zeroExtend 64)).advancePC
  have load := literal_site_step (s := ready) (site := site) (i := ⟨25, by decide⟩)
    (inst := loadLiteralByte) loaded running readyPC (by decide +kernel)
  have evalLoad : (program base).evalInst loadLiteralByte ready = loadedByte := by
    have source : ready.readReg64 .x17 = inputAddr := rfl
    have memory : ready.mem = s.mem := rfl
    simp [Program.evalInst, loadLiteralByte, execInstWithSvc, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Reg.x17, evalAddrMode, MemWidth.bytes,
      source, memory, inputAddr, readable, Memory.readSized, loadedByte, value]
  rw [evalLoad] at load
  have loadedPC : loadedByte.pc = site.pc base 26 := by
    change ready.pc + 4#64 = _
    rw [readyPC]
    exact site.move_pc base (by decide +kernel)
  let stored := ((loadedByte.setMem (copyTailByte s)).writeReg64 .x5 (s.readReg64 .x5 + 1)).advancePC
  have store := literal_site_step (s := loadedByte) (site := site) (i := ⟨26, by decide⟩)
    (inst := storeLiteralByte) loaded running loadedPC (by decide +kernel)
  have evalStore : (program base).evalInst storeLiteralByte loadedByte = stored := by
    have target : loadedByte.readReg64 .x5 = s.readReg64 .x5 := rfl
    have memory : loadedByte.mem = s.mem := rfl
    have byte : (loadedByte.readReg64 .x0).truncate 8 = value := by
      apply BitVec.eq_of_toNat_eq
      change (((((value.setWidth 64).setWidth 32).setWidth 64).setWidth 8)).toNat = value.toNat
      simp only [BitVec.toNat_setWidth]
      have fit := value.isLt
      omega
    simp [Program.evalInst, storeLiteralByte, execInstWithSvc, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Reg.x5, evalAddrMode, MemWidth.bytes, target,
      memory, writable, Memory.writeSized, byte, stored, copyTailByte, value, inputAddr]
  rw [evalStore] at store
  have storedPC : stored.pc = site.pc base 27 := by
    change loadedByte.pc + 4#64 = _
    rw [loadedPC]
    exact site.move_pc base (by decide +kernel)
  let count := s.readReg64 .x16
  let decreased := (stored.writeReg64 .x16 (count - 1)).advancePC
  have decrement := literal_site_step (s := stored) (site := site) (i := ⟨27, by decide⟩)
    (inst := decLiteralCount) code running storedPC (by decide +kernel)
  have evalDecrement : (program base).evalInst decLiteralCount stored = decreased := by
    change (stored.writeReg64 .x16 (evalAddSub .W64 .SUB count 1 none).1).advancePC = _
    have result : (evalAddSub .W64 .SUB count 1 none).1 = count - 1 := by
      simp only [evalAddSub, AddWithCarry64]
      bv_normalize
    rw [result]
  rw [evalDecrement] at decrement
  have decreasedPC : decreased.pc = site.pc base 28 := by
    change stored.pc + 4#64 = _
    rw [storedPC]
    exact site.move_pc base (by decide +kernel)
  let finish := decreased.setPC s.pc
  have jump := literal_site_step (s := decreased) (site := site) (i := ⟨28, by decide⟩)
    (inst := jumpLiteralTail) code running decreasedPC (by decide +kernel)
  have evalJump : (program base).evalInst jumpLiteralTail decreased = finish := by
    change decreased.setPC (decreased.pc + (-16#64)) = decreased.setPC s.pc
    rw [decreasedPC, pc, site.move_pc base (startIndex := 28) (endIndex := 24) (by decide +kernel)]
  rw [evalJump] at jump
  exact ⟨finish, .step guard (.step load (.step store (.step decrement (.step jump (.refl _))))),
    rfl, rfl, rfl, rfl, rfl, running, ⟨rfl, rfl, rfl⟩⟩


/-- The byte-tail loop's exact sequence of memory writes, including the
order in which it observes source bytes. -/
def literalTailMemory (mem : Memory) (src dst : Addr) : Nat → Memory
  | 0 => mem
  | n + 1 => literalTailMemory (mem.write8 dst (mem.read8 src)) (src + 1) (dst + 1) n

/-- Permission to carry out the byte-tail loop and fetch its linked code.
Each write must preserve the instruction image needed for the remainder. -/
def TailAccess (base : Addr) (mem : Memory) (src dst : Addr) : Nat → Prop
  | 0 => HasImage base mem
  | n + 1 => HasImage base mem ∧ mem.canRead src 1 = true ∧ mem.canWrite dst 1 = true ∧
    TailAccess base (mem.write8 dst (mem.read8 src)) (src + 1) (dst + 1) n

private theorem TailAccess.image {base : Addr} {mem : Memory} {src dst : Addr} {n : Nat}
    (access : TailAccess base mem src dst n) : HasImage base mem := by
  cases n with
  | zero => exact access
  | succ => exact access.1

set_option maxRecDepth 4096 in
/-- The complete linked byte-tail loop copies its entire remainder, then
arrives at the cursor-release instruction. -/
theorem tail_steps {base : Addr} {site : LiteralSite} {s : State} {n : Nat}
    (running : s.status = .Running) (pc : s.pc = site.pc base 24)
    (count : (s.readReg64 .x16).toNat = n)
    (access : TailAccess base s.mem (s.readReg64 .x17) (s.readReg64 .x5) n) :
    ∃ st, CountedEmitSteps base s st (5 * n + 1) ∧ st.pc = site.pc base 29 ∧
      st.mem = literalTailMemory s.mem (s.readReg64 .x17) (s.readReg64 .x5) n ∧
      st.readReg64 .x17 = s.readReg64 .x17 + BitVec.ofNat 64 n ∧
      st.readReg64 .x5 = s.readReg64 .x5 + BitVec.ofNat 64 n ∧
      st.readReg64 .x16 = 0 ∧ st.status = .Running ∧ ReturnContext s st := by
  induction n generalizing s with
  | zero =>
    have zeroCount : s.readReg64 .x16 = 0 := BitVec.eq_of_toNat_eq count
    let finish := s.setPC (site.pc base 29)
    have jump := literal_site_step (s := s) (site := site) (i := ⟨24, by decide⟩)
      (inst := branchLiteralDone) access.image running pc (by decide +kernel)
    have evalJump : (program base).evalInst branchLiteralDone s = finish := by
      change (if s.readReg64 .x16 == 0 then s.setPC (s.pc + 0x14#64) else s.advancePC) = _
      rw [zeroCount, pc]
      change s.setPC (site.pc base 24 + 0x14#64) = s.setPC (site.pc base 29)
      rw [site.move_pc base (startIndex := 24) (endIndex := 29) (by decide +kernel)]
    rw [evalJump] at jump
    refine ⟨finish, .step jump (.refl _), rfl, rfl, ?_, ?_, zeroCount, running, ⟨rfl, rfl, rfl⟩⟩
    · change s.readReg64 .x17 = s.readReg64 .x17 + 0#64
      exact (BitVec.add_zero _).symm
    · change s.readReg64 .x5 = s.readReg64 .x5 + 0#64
      exact (BitVec.add_zero _).symm
  | succ n ih =>
    have nonzero : s.readReg64 .x16 ≠ 0 := by
      intro zeroCount
      simp [zeroCount] at count
    obtain ⟨st, trip, retPC, memory, input, output, remaining, live, kept⟩ :=
      tail_byte_steps access.1 running pc nonzero access.2.1 access.2.2.1
        (TailAccess.image access.2.2.2)
    have restCount : (st.readReg64 .x16).toNat = n := by
      rw [remaining, BitVec.toNat_sub, count]
      have fit := (s.readReg64 .x16).isLt
      rw [count] at fit
      change (2 ^ 64 - 1 + (n + 1)) % 2 ^ 64 = n
      omega
    have restAccess : TailAccess base st.mem (st.readReg64 .x17) (st.readReg64 .x5) n := by
      rw [memory, input, output]
      exact access.2.2.2
    obtain ⟨final, rest, finalPC, finalMemory, finalInput, finalOutput, done, liveFinal, keptFinal⟩ :=
      ih live (retPC.trans pc) restCount restAccess
    refine ⟨final, ?_, finalPC, ?_, ?_, ?_, done, liveFinal, kept.trans keptFinal⟩
    · rw [show 5 * (n + 1) + 1 = 5 + (5 * n + 1) by omega]
      exact trip.append rest
    · rw [finalMemory, memory, input, output]
      rfl
    · rw [finalInput, input, BitVec.add_assoc]
      congr 1
      exact BitVec.eq_of_toNat_eq (by simp [Nat.add_comm])
    · rw [finalOutput, output, BitVec.add_assoc]
      congr 1
      exact BitVec.eq_of_toNat_eq (by simp [Nat.add_comm])

end Snappy.CompressBlock.ARM64
