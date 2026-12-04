import SnappyProofs.CompressBlock.ARM64MemoryRefinement
import SnappyProofs.CompressBlock.ARM64Trace

namespace Snappy.CompressBlock.ARM64

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

open Arm64

private theorem address_setMem (s : State) (m : Memory) (mode : AddrMode) :
    evalAddrMode (s.setMem m) mode = evalAddrMode s mode := by
  cases mode <;> rfl

private theorem aligned_setMem (s : State) (m : Memory) (mode : AddrMode) :
    checkAddrSPAligned (s.setMem m) mode = checkAddrSPAligned s mode := by
  cases mode <;> rfl

private theorem readReg_setMem (s : State) (m : Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

private theorem readWidth_setMem (s : State) (m : Memory) (w : Width) (r : Reg) :
    (s.setMem m).readReg w r = s.readReg w r := by
  cases w <;> simp [State.readReg, State.readReg32, readReg_setMem]

theorem success_enabled {s good : State} {condition : Bool} {message : String}
    (success : (if !condition then s.setStatus (.Exception message) else good).status = .Running) :
    condition = true := by
  cases condition <;> simp [State.setStatus] at success ⊢

private theorem runLdr {s : State} {full : Memory} (sub : MemRefines s.mem full)
    (w : Width) (size : MemWidth) (signed : Bool) (r : Reg) (mode : AddrMode)
    (success : (execLdr w size signed r mode s).status = .Running) :
    execLdr w size signed r mode (s.setMem full) = (execLdr w size signed r mode s).setMem full ∧
      MemRefines (execLdr w size signed r mode s).mem full := by
  rcases eval : evalAddrMode s mode with ⟨address, writeback⟩
  have aligned : checkAddrSPAligned s mode = true := success_enabled success
  have accessible : s.mem.canRead address size.bytes = true := by
    apply success_enabled (s := s) (message := "permission fault")
    simpa only [execLdr, eval, aligned, Bool.not_true, Bool.false_eq_true, ite_false] using success
  have read := sub.readSized (signed := signed) accessible
  have accept := sub.canRead accessible
  simp only [execLdr, address_setMem, aligned_setMem, eval, aligned, Bool.not_true, Bool.false_eq_true, ite_false,
    ite_true, accessible, show (s.setMem full).mem = full by rfl, accept, ← read]
  cases writeback with
  | none => exact ⟨rfl, sub⟩
  | some wb => obtain ⟨r, new⟩ := wb; exact ⟨rfl, sub⟩

private theorem runStr {s : State} {full : Memory} (sub : MemRefines s.mem full)
    (size : MemWidth) (r : Reg) (mode : AddrMode)
    (success : (execStr size r mode s).status = .Running) :
    ∃ nextFull, execStr size r mode (s.setMem full) = (execStr size r mode s).setMem nextFull ∧
      MemRefines (execStr size r mode s).mem nextFull := by
  rcases h : evalAddrMode s mode with ⟨address, writeback⟩
  have aligned : checkAddrSPAligned s mode = true := success_enabled success
  have accessible : s.mem.canWrite address size.bytes = true := by
    apply success_enabled (s := s) (message := "permission fault")
    simpa only [execStr, h, aligned, Bool.not_true, Bool.false_eq_true, ite_false] using success
  have accept := sub.canWrite accessible
  refine ⟨full.writeSized size address (s.readReg64 r), ?_, ?_⟩ <;>
    simp only [execStr, address_setMem, aligned_setMem, h, aligned, Bool.not_true, Bool.false_eq_true, ite_false,
      ite_true, accessible, show (s.setMem full).mem = full by rfl, accept, readReg_setMem]
  · cases writeback with
    | none => rfl
    | some wb => cases wb; rfl
  · cases writeback with
    | none => exact sub.writeSized address _ size
    | some wb => cases wb; exact sub.writeSized address _ size

def pairStep (w : Width) : Addr :=
  match w with | .W32 => 4#64 | .W64 => 8#64

def pairSize (w : Width) : MemWidth :=
  match w with | .W32 => .W32 | .W64 => .X64

def loadPairBody (s : State) (w : Width) (signed : Bool) (r r' : Reg) (mode : AddrMode) : State :=
  let (address, wb) := evalAddrMode s mode
  let size := if signed then .W32 else pairSize w
  let next := address + (if signed then 4#64 else pairStep w)
  if !(s.mem.canRead address size.bytes && s.mem.canRead next size.bytes) then
    s.setStatus (.Exception "permission fault")
  else
    let first := s.mem.readSized size signed address
    let second := s.mem.readSized size signed next
    let begin := match wb with | some (reg, value) => s.writeReg64 reg value | none => s
    let out := if signed then .W64 else w
    ((begin.writeReg out r first).writeReg out r' second).advancePC

theorem ldp_body (s : State) (w : Width) (signed : Bool) (r r' : Reg) (mode : AddrMode) :
    execLdp w signed r r' mode s = (if !checkAddrSPAligned s mode then
      s.setStatus (.Exception "SP alignment fault") else loadPairBody s w signed r r' mode) := by
  cases w <;> cases signed <;> rfl

def storePairBody (s : State) (w : Width) (r r' : Reg) (mode : AddrMode) : State :=
  let (address, wb) := evalAddrMode s mode
  let size := pairSize w
  let next := address + pairStep w
  if !(s.mem.canWrite address size.bytes && s.mem.canWrite next size.bytes) then
    s.setStatus (.Exception "permission fault")
  else
    let updated := (s.mem.writeSized size address (s.readReg64 r)).writeSized size next (s.readReg64 r')
    let stored := s.setMem updated
    let finish := match wb with | some (reg, value) => stored.writeReg64 reg value | none => stored
    finish.advancePC

theorem stp_body (s : State) (w : Width) (r r' : Reg) (mode : AddrMode) :
    execStp w r r' mode s = (if !checkAddrSPAligned s mode then
      s.setStatus (.Exception "SP alignment fault") else storePairBody s w r r' mode) := by
  cases w <;> rfl

private theorem runLdp {s : State} {full : Memory} (sub : MemRefines s.mem full)
    (w : Width) (signed : Bool) (r r' : Reg) (mode : AddrMode)
    (success : (execLdp w signed r r' mode s).status = .Running) :
    execLdp w signed r r' mode (s.setMem full) = (execLdp w signed r r' mode s).setMem full ∧
      MemRefines (execLdp w signed r r' mode s).mem full := by
  rw [ldp_body] at success
  have aligned := success_enabled success
  rw [ldp_body, ldp_body, aligned_setMem]
  simp only [aligned, Bool.not_true, Bool.false_eq_true, ite_false] at success ⊢
  rcases h : evalAddrMode s mode with ⟨address, wb⟩
  unfold loadPairBody at success ⊢
  rw [h] at success
  rw [address_setMem, h]
  let size : MemWidth := if signed then .W32 else pairSize w
  let next := address + (if signed then 4#64 else pairStep w)
  have accessible : (s.mem.canRead address size.bytes && s.mem.canRead next size.bytes) = true :=
    success_enabled success
  have each : s.mem.canRead address size.bytes = true ∧ s.mem.canRead next size.bytes = true := by
    simpa only [Bool.and_eq_true] using accessible
  have accept : (full.canRead address size.bytes && full.canRead next size.bytes) = true := by
    rw [sub.canRead each.1, sub.canRead each.2]
    rfl
  have lo := sub.readSized (signed := signed) each.1
  have hi := sub.readSized (signed := signed) each.2
  dsimp only [size, next] at accessible accept lo hi
  simp only [show (s.setMem full).mem = full by rfl, accessible, accept,
    Bool.not_true, Bool.false_eq_true, ite_false, ← lo, ← hi]
  cases wb with
  | none => exact ⟨rfl, sub⟩
  | some wb => cases wb; exact ⟨rfl, sub⟩

private theorem runStp {s : State} {full : Memory} (sub : MemRefines s.mem full)
    (w : Width) (r r' : Reg) (mode : AddrMode)
    (success : (execStp w r r' mode s).status = .Running) :
    ∃ nextFull, execStp w r r' mode (s.setMem full) = (execStp w r r' mode s).setMem nextFull ∧
      MemRefines (execStp w r r' mode s).mem nextFull := by
  rw [stp_body] at success
  have aligned := success_enabled success
  rw [stp_body, stp_body, aligned_setMem]
  simp only [aligned, Bool.not_true, Bool.false_eq_true, ite_false] at success ⊢
  rcases h : evalAddrMode s mode with ⟨address, wb⟩
  unfold storePairBody at success ⊢
  rw [h] at success
  rw [address_setMem, h]
  let size := pairSize w
  let next := address + pairStep w
  have accessible : (s.mem.canWrite address size.bytes && s.mem.canWrite next size.bytes) = true :=
    success_enabled success
  have each : s.mem.canWrite address size.bytes = true ∧ s.mem.canWrite next size.bytes = true := by
    simpa only [Bool.and_eq_true] using accessible
  have accept : (full.canWrite address size.bytes && full.canWrite next size.bytes) = true := by
    rw [sub.canWrite each.1, sub.canWrite each.2]
    rfl
  let nextFull := (full.writeSized size address (s.readReg64 r)).writeSized size next (s.readReg64 r')
  have updated := (sub.writeSized address (s.readReg64 r) size).writeSized next (s.readReg64 r') size
  dsimp only [size, next] at accessible accept updated nextFull
  refine ⟨nextFull, ?_, ?_⟩ <;>
    simp only [show (s.setMem full).mem = full by rfl, accessible, accept,
      Bool.not_true, Bool.false_eq_true, ite_false, readReg_setMem]
  · cases wb with
    | none => rfl
    | some wb => cases wb; rfl
  · cases wb with
    | none => exact updated
    | some wb => cases wb; exact updated

/-- A successful linked instruction under the restricted memory
takes the same action when replayed under the full memory. -/
private theorem eval_replay {base : Addr} {s : State} {full : Memory} {op : Instr}
    (sub : MemRefines s.mem full) (allowed : permitted op = true)
    (success : ((program base).evalInst op s).status = .Running) :
    ∃ nextFull, (program base).evalInst op (s.setMem full) = ((program base).evalInst op s).setMem nextFull ∧
      MemRefines ((program base).evalInst op s).mem nextFull := by
  cases op <;> try contradiction
  case ldr w width signed r mode => exact ⟨full, runLdr sub w width signed r mode success⟩
  case str width r mode => exact runStr sub width r mode success
  case ldp w signed r r' mode => exact ⟨full, runLdp sub w signed r r' mode success⟩
  case stp w r r' mode => exact runStp sub w r r' mode success
  all_goals
    simp only [Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
      execLogicalImm, execLogicalShift, execMoveWide, execBitfield, execDataProc2, execDataProc3,
      readReg_setMem, readWidth_setMem, show (s.setMem full).pstate = s.pstate by rfl]
    first
    | exact ⟨full, rfl, sub⟩
    | (split <;> first | exact ⟨full, rfl, sub⟩ | (split <;> exact ⟨full, rfl, sub⟩))

theorem Retirement.replay {base : Addr} {op : Instr} {s t : State} (retired : Retirement base op s t)
    {full : Memory} (sub : MemRefines s.mem full) :
    ∃ nextFull, MemRefines t.mem nextFull ∧
      Nonempty (Retirement base op (s.setMem full) (t.setMem nextFull)) := by
  have allowed := image_permitted retired.index
  rw [retired.opcode] at allowed
  have live := retired.afterRunning
  rw [← retired.evaluated] at live
  obtain ⟨nextFull, computes, safe⟩ := eval_replay (base := base) sub allowed live
  rw [retired.evaluated] at computes safe
  exact ⟨nextFull, safe, ⟨⟨retired.index, retired.pc, retired.opcode, sub.image retired.image,
    retired.running, retired.afterRunning, computes⟩⟩⟩

private theorem observation_setMem (s t : State) (op : Instr) (m n : Memory) :
    observation (s.setMem m) (t.setMem n) op = observation s t op := by
  cases op <;> simp only [observation, dataAccess, address_setMem,
    show (s.setMem m).pc = s.pc by rfl, show (t.setMem n).pc = t.pc by rfl]

theorem Invocation.replay {base : Addr} {s t : State} {count : Nat} {trace : List Access}
    (invocation : Invocation base s t count trace) {full : Memory} (sub : MemRefines s.mem full) :
    ∃ nextFull, MemRefines t.mem nextFull ∧ Invocation base (s.setMem full) (t.setMem nextFull) count trace := by
  induction invocation generalizing full with
  | returned last =>
    obtain ⟨nextFull, embeds, ⟨same⟩⟩ := last.replay sub
    refine ⟨nextFull, embeds, ?_⟩
    simpa only [observation_setMem] using (Invocation.returned same)
  | executed first returns _ recurse =>
    obtain ⟨middleFull, embeds, ⟨same⟩⟩ := first.replay sub
    obtain ⟨nextFull, finalEmbed, tail⟩ := recurse embeds
    refine ⟨nextFull, finalEmbed, ?_⟩
    simpa only [observation_setMem] using (Invocation.executed same returns tail)

end Snappy.CompressBlock.ARM64
