import SnappyProofs.CompressBlock.ARM64LiteralSites

namespace Snappy.CompressBlock.ARM64

open Arm64

private def cmpLiteralCount : Instr := .addSubImm .W64 .SUBS .xzr .x16 8 false
private def branchLiteralTail : Instr := .bCond .CC 0x14
private def loadLiteralWord : Instr := .ldr .W64 .X64 false .x0 (.PostIndex .x17 8)
private def storeLiteralWord : Instr := .str .X64 .x0 (.PostIndex .x5 8)
private def decLiteralCount : Instr := .addSubImm .W64 .SUB .x16 .x16 8 false
private def jumpLiteralWord : Instr := .b (-20)

def copyLiteralWord (s : State) : Memory :=
  s.mem.write64 (s.readReg64 .x5) (s.mem.read64 (s.readReg64 .x17))

/-- One word-loop iteration copies eight source bytes, advances both
pointers, and comes back to the size check with eight fewer bytes. -/
theorem literal_word_steps {base : Addr} {site : LiteralSite} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = site.pc base 18)
    (atLeastWord : 8 ≤ (s.readReg64 .x16).toNat)
    (readable : s.mem.canRead (s.readReg64 .x17) 8 = true)
    (writable : s.mem.canWrite (s.readReg64 .x5) 8 = true)
    (code : HasImage base (copyLiteralWord s)) :
    ∃ st, CountedEmitSteps base s st 6 ∧ st.pc = s.pc ∧ st.mem = copyLiteralWord s ∧
      st.readReg64 .x17 = s.readReg64 .x17 + 8 ∧ st.readReg64 .x5 = s.readReg64 .x5 + 8 ∧
      st.readReg64 .x16 = s.readReg64 .x16 - 8 ∧ st.status = .Running ∧ ReturnContext s st := by
  let compared := (program base).evalInst cmpLiteralCount s
  have compare : EmitStep base s compared :=
    literal_site_step (s := s) (site := site) (i := ⟨18, by decide⟩)
      (inst := cmpLiteralCount) loaded running pc (by decide +kernel)
  have comparedPC : compared.pc = site.pc base 19 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact site.move_pc base (by decide +kernel)
  have carry : compared.pstate.c = true := by
    change (evalAddSub .W64 .SUBS (s.readReg64 .x16) 8#64 none).2.get!.c = true
    rw [Snappy.ReadLength.ARM64.compare_carry]
    exact decide_eq_true atLeastWord
  let ready := compared.advancePC
  have guard := literal_site_step (s := compared) (site := site) (i := ⟨19, by decide⟩)
    (inst := branchLiteralTail) loaded running comparedPC (by decide +kernel)
  have evalGuard : (program base).evalInst branchLiteralTail compared = ready := by
    change (if !compared.pstate.c then compared.setPC (compared.pc + 0x14#64)
      else compared.advancePC) = _
    rw [carry]
    rfl
  rw [evalGuard] at guard
  have readyPC : ready.pc = site.pc base 20 := by
    change compared.pc + 4#64 = _
    rw [comparedPC]
    exact site.move_pc base (by decide +kernel)
  let inputAddr := s.readReg64 .x17
  let value := s.mem.read64 inputAddr
  let loadedWord := ((ready.writeReg64 .x17 (inputAddr + 8)).writeReg .W64
    .x0 value).advancePC
  have load := literal_site_step (s := ready) (site := site) (i := ⟨20, by decide⟩)
    (inst := loadLiteralWord) loaded running readyPC (by decide +kernel)
  have evalLoad : (program base).evalInst loadLiteralWord ready = loadedWord := by
    have source : ready.readReg64 .x17 = inputAddr := rfl
    have memory : ready.mem = s.mem := rfl
    simp [Program.evalInst, loadLiteralWord, execInstWithSvc, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Reg.x17, evalAddrMode, MemWidth.bytes,
      source, memory, inputAddr, readable, Memory.readSized, loadedWord, value]
  rw [evalLoad] at load
  have loadedPC : loadedWord.pc = site.pc base 21 := by
    change ready.pc + 4#64 = _
    rw [readyPC]
    exact site.move_pc base (by decide +kernel)
  let stored := ((loadedWord.setMem (copyLiteralWord s)).writeReg64 .x5 (s.readReg64 .x5 + 8)).advancePC
  have store := literal_site_step (s := loadedWord) (site := site) (i := ⟨21, by decide⟩)
    (inst := storeLiteralWord) loaded running loadedPC (by decide +kernel)
  have evalStore : (program base).evalInst storeLiteralWord loadedWord = stored := by
    have target : loadedWord.readReg64 .x5 = s.readReg64 .x5 := rfl
    have memory : loadedWord.mem = s.mem := rfl
    have word : loadedWord.readReg64 .x0 = value := rfl
    simp [Program.evalInst, storeLiteralWord, execInstWithSvc, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Reg.x5, evalAddrMode, MemWidth.bytes, target,
      memory, writable, Memory.writeSized, word, stored, copyLiteralWord, value, inputAddr]
  rw [evalStore] at store
  have storedPC : stored.pc = site.pc base 22 := by
    change loadedWord.pc + 4#64 = _
    rw [loadedPC]
    exact site.move_pc base (by decide +kernel)
  let count := s.readReg64 .x16
  let decreased := (stored.writeReg64 .x16 (count - 8)).advancePC
  have decrement := literal_site_step (s := stored) (site := site) (i := ⟨22, by decide⟩)
    (inst := decLiteralCount) code running storedPC (by decide +kernel)
  have evalDecrement : (program base).evalInst decLiteralCount stored = decreased := by
    change (stored.writeReg64 .x16 (evalAddSub .W64 .SUB count 8 none).1).advancePC = _
    have result : (evalAddSub .W64 .SUB count 8 none).1 = count - 8 := by
      simp only [evalAddSub, AddWithCarry64]
      bv_normalize
    rw [result]
  rw [evalDecrement] at decrement
  have decreasedPC : decreased.pc = site.pc base 23 := by
    change stored.pc + 4#64 = _
    rw [storedPC]
    exact site.move_pc base (by decide +kernel)
  let finish := decreased.setPC s.pc
  have jump := literal_site_step (s := decreased) (site := site) (i := ⟨23, by decide⟩)
    (inst := jumpLiteralWord) code running decreasedPC (by decide +kernel)
  have evalJump : (program base).evalInst jumpLiteralWord decreased = finish := by
    change decreased.setPC (decreased.pc + (-20#64)) = decreased.setPC s.pc
    rw [decreasedPC, pc, site.move_pc base (startIndex := 23) (endIndex := 18) (by decide +kernel)]
  rw [evalJump] at jump
  exact ⟨finish, .step compare (.step guard (.step load (.step store (.step decrement (.step jump (.refl _)))))),
    rfl, rfl, rfl, rfl, rfl, running, ⟨rfl, rfl, rfl⟩⟩

/-- The literal loop's word part, leaving the final zero to seven bytes
to the byte-tail loop. -/
def literalWordsMemory (mem : Memory) (src dst : Addr) (words : Nat) : Memory :=
  match words with
  | 0 => mem
  | n + 1 => literalWordsMemory (mem.write64 dst (mem.read64 src)) (src + 8) (dst + 8) n

def WordAccess (base : Addr) (mem : Memory) (src dst : Addr) (words : Nat) : Prop :=
  match words with
  | 0 => HasImage base mem
  | n + 1 => HasImage base mem ∧ mem.canRead src 8 = true ∧ mem.canWrite dst 8 = true ∧
    WordAccess base (mem.write64 dst (mem.read64 src)) (src + 8) (dst + 8) n

private theorem WordAccess.image {base : Addr} {mem : Memory} {src dst : Addr} {n : Nat}
    (access : WordAccess base mem src dst n) : HasImage base mem := by
  cases n with
  | zero => exact access
  | succ => exact access.1

set_option maxRecDepth 4096 in
/-- The whole linked word loop copies every full eight-byte word before
taking the branch to the residual byte loop. -/
theorem literal_words_steps {base : Addr} {site : LiteralSite} {s : State} {words tail : Nat}
    (running : s.status = .Running) (pc : s.pc = site.pc base 18)
    (count : (s.readReg64 .x16).toNat = 8 * words + tail)
    (tailFits : tail < 8)
    (access : WordAccess base s.mem (s.readReg64 .x17) (s.readReg64 .x5) words) :
    ∃ st, CountedEmitSteps base s st (6 * words + 2) ∧ st.pc = site.pc base 24 ∧
      st.mem = literalWordsMemory s.mem (s.readReg64 .x17) (s.readReg64 .x5) words ∧
      st.readReg64 .x17 = s.readReg64 .x17 + BitVec.ofNat 64 (8 * words) ∧
      st.readReg64 .x5 = s.readReg64 .x5 + BitVec.ofNat 64 (8 * words) ∧
      (st.readReg64 .x16).toNat = tail ∧ st.status = .Running ∧ ReturnContext s st := by
  induction words generalizing s with
  | zero =>
    let compared := (program base).evalInst cmpLiteralCount s
    let exit := compared.setPC (site.pc base 24)
    have cmp : EmitStep base s compared :=
      literal_site_step (site := site) (i := ⟨18, by decide⟩)
        (inst := cmpLiteralCount) access.image running pc (by decide +kernel)
    have comparedPC : compared.pc = site.pc base 19 := by
      change s.pc + 4#64 = _
      rw [pc]
      exact site.move_pc base (by decide +kernel)
    have carry : compared.pstate.c = false := by
      change (evalAddSub .W64 .SUBS (s.readReg64 .x16) 8#64 none).2.get!.c = false
      rw [Snappy.ReadLength.ARM64.compare_carry]
      exact decide_eq_false (by change ¬8 ≤ (s.readReg64 .x16).toNat; omega)
    have branch := literal_site_step (s := compared) (site := site) (i := ⟨19, by decide⟩)
      (inst := branchLiteralTail) access.image running comparedPC (by decide +kernel)
    have evalBranch : (program base).evalInst branchLiteralTail compared = exit := by
      change (if !compared.pstate.c then compared.setPC (compared.pc + 0x14#64)
        else compared.advancePC) = _
      rw [carry, comparedPC]
      change compared.setPC (site.pc base 19 + 0x14#64) = compared.setPC (site.pc base 24)
      rw [site.move_pc base (startIndex := 19) (endIndex := 24) (by decide +kernel)]
    rw [evalBranch] at branch
    refine ⟨exit, .step cmp (.step branch (.refl _)), rfl, rfl, ?_, ?_, ?_, running, ⟨rfl, rfl, rfl⟩⟩
    · change s.readReg64 .x17 = s.readReg64 .x17 + 0#64
      exact (BitVec.add_zero _).symm
    · change s.readReg64 .x5 = s.readReg64 .x5 + 0#64
      exact (BitVec.add_zero _).symm
    · exact Nat.zero_add tail ▸ count
  | succ n ih =>
    have full : 8 ≤ (s.readReg64 .x16).toNat := by omega
    obtain ⟨st, trip, retPC, memory, input, output, remaining, live, kept⟩ :=
      literal_word_steps access.1 running pc full access.2.1 access.2.2.1
        (WordAccess.image access.2.2.2)
    have restCount : (st.readReg64 .x16).toNat = 8 * n + tail := by
      rw [remaining, BitVec.toNat_sub, count]
      have fit := (s.readReg64 .x16).isLt
      rw [count] at fit
      change (2 ^ 64 - 8 + (8 * (n + 1) + tail)) % 2 ^ 64 = _
      omega
    have restAccess : WordAccess base st.mem (st.readReg64 .x17) (st.readReg64 .x5) n := by
      rw [memory, input, output]
      exact access.2.2.2
    obtain ⟨final, rest, finalPC, finalMemory, finalInput, finalOutput, done, liveFinal, keptFinal⟩ :=
      ih live (retPC.trans pc) restCount restAccess
    refine ⟨final, ?_, finalPC, ?_, ?_, ?_, done, liveFinal, kept.trans keptFinal⟩
    · rw [show 6 * (n + 1) + 2 = 6 + (6 * n + 2) by omega]
      exact trip.append rest
    · rw [finalMemory, memory, input, output]
      rfl
    · rw [finalInput, input, BitVec.add_assoc, show 8 * (n + 1) = 8 + 8 * n by omega,
        BitVec.ofNat_add]
      rfl
    · rw [finalOutput, output, BitVec.add_assoc, show 8 * (n + 1) = 8 + 8 * n by omega,
        BitVec.ofNat_add]
      rfl

end Snappy.CompressBlock.ARM64
