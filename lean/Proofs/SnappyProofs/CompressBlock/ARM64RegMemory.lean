import SnappyProofs.CompressBlock.ARM64RegALU
import SnappyProofs.CompressBlock.ARM64Replay

namespace Snappy.CompressBlock.ARM64

open Arm64

set_option linter.unusedSimpArgs false

private def allowedDestination (r : Reg) : Bool :=
  clobberable (fun i => decide (i.toNat < 18 ∧ i ≠ 1 ∧ i ≠ 2)) r

private theorem real_dest {r : Reg} (ok : allowedDestination r = true) : r ≠ .gpr 31 := by
  intro bad
  subst r
  contradiction

private def allowedMode (mode : AddrMode) : Bool :=
  localAddr (fun i => decide (i.toNat < 18 ∧ i ≠ 1 ∧ i ≠ 2)) mode

private def writebackMask : AddrMode → LiveMask
  | .PreIndex r _ | .PostIndex r _ => reg r
  | _ => 0#33

private def applyWriteback (s : State) : Option (Reg × Addr) → State
  | none => s
  | some (d, v) => s.writeReg64 d v

private theorem mem_after_writeback (s : State) (update : Option (Reg × Addr)) :
    (applyWriteback s update).mem = s.mem := by
  cases update with
  | none => rfl
  | some p => cases p; rfl

private theorem writeback_live {a b setup : State} {future : LiveMask} {mode : AddrMode}
    {addr : Addr} {wb : Option (Reg × Addr)}
    (h : evalAddrMode setup mode = (addr, wb)) (allowed : allowedMode mode = true)
    (kept : RegistersAgree a b (future &&& (~~~writebackMask mode))) :
    RegistersAgree (applyWriteback a wb) (applyWriteback b wb) future := by
  cases mode with
  | Offset | UnscaledOffset | RegOffset =>
    simp only [evalAddrMode, Prod.mk.injEq] at h
    rw [← h.2]
    simpa only [applyWriteback, writebackMask, BitVec.not_zero, BitVec.and_allOnes] using kept
  | PreIndex d _ | PostIndex d _ =>
    simp only [evalAddrMode, Prod.mk.injEq] at h
    rw [← h.2]
    exact kept.write64 d (real_dest allowed) _

private theorem ldr_write_mask (w : Width) (sz : MemWidth) (sign : Bool) (d : Reg) (mode : AddrMode) :
    registersWritten (.ldr w sz sign d mode) = reg d ||| writebackMask mode := by
  cases mode <;> rfl

private theorem ldp_write_mask (w : Width) (sign : Bool) (d e : Reg) (mode : AddrMode) :
    registersWritten (.ldp w sign d e mode) = reg d ||| reg e ||| writebackMask mode := by
  cases mode <;> rfl

private theorem str_write_mask (sz : MemWidth) (r : Reg) (mode : AddrMode) :
    registersWritten (.str sz r mode) = writebackMask mode := by
  cases mode <;> rfl

private theorem stp_write_mask (w : Width) (r r' : Reg) (mode : AddrMode) :
    registersWritten (.stp w r r' mode) = writebackMask mode := by
  cases mode <;> rfl

private theorem clear_swap (future x y : LiveMask) :
    future &&& ~~~(x ||| y) = (future &&& ~~~x) &&& ~~~y := by
  rw [BitVec.not_or, BitVec.and_assoc]

theorem single_load_live {a b : State} {future : LiveMask} (w : Width) (width : MemWidth)
    (signed : Bool) (rt : Reg) (mode : AddrMode)
    (allowed : permitted (.ldr w width signed rt mode) = true)
    (same : RegistersAgree a b (registersRead (.ldr w width signed rt mode)))
    (kept : RegistersAgree a b (future &&& (~~~registersWritten (.ldr w width signed rt mode))))
    (sameMem : a.mem = b.mem)
    (aliveA : (execLdr w width signed rt mode a).status = .Running)
    (aliveB : (execLdr w width signed rt mode b).status = .Running) :
    let sa := execLdr w width signed rt mode a
    let sb := execLdr w width signed rt mode b
    sa.mem = sb.mem ∧ RegistersAgree sa sb future := by
  have addresses : AddressOperandsAgree a b mode := same.data (op := .ldr w width signed rt mode)
  have eqAddr := (evalAddrMode_agrees addresses).symm
  have alA := success_enabled aliveA
  have alB := success_enabled aliveB
  rcases ha : evalAddrMode a mode with ⟨address, wb⟩
  have hb := eqAddr.trans ha
  have access : a.mem.canRead address width.bytes = true := by
    apply success_enabled (s := a) (message := "permission fault")
    simpa only [execLdr, alA, ha, Bool.not_true, Bool.false_eq_true, ite_false] using aliveA
  have other := sameMem ▸ access
  let value := a.mem.readSized width signed address
  have evalA : execLdr w width signed rt mode a =
      ((applyWriteback a wb).writeReg w rt value).advancePC := by
    simp only [execLdr, ha, alA, access, Bool.not_true, Bool.false_eq_true, ite_false]
    cases wb with
    | none => rfl
    | some p => cases p; rfl
  have evalB : execLdr w width signed rt mode b =
      ((applyWriteback b wb).writeReg w rt value).advancePC := by
    simp only [execLdr, hb, alB, other, access, Bool.not_true, Bool.false_eq_true, ite_false, value, ← sameMem]
    cases wb with
    | none => rfl
    | some p => cases p; rfl
  dsimp only
  rw [evalA, evalB]
  have grants : allowedDestination rt = true ∧ allowedMode mode = true := by
    change (allowedDestination rt && allowedMode mode) = true at allowed
    rwa [Bool.and_eq_true] at allowed
  rw [ldr_write_mask, clear_swap] at kept
  have afterWB := writeback_live ha grants.2 kept
  exact ⟨(mem_after_writeback a wb).trans (sameMem.trans (mem_after_writeback b wb).symm),
    (afterWB.writeWidth rt (real_dest grants.1) w value).advance⟩

theorem single_store_live {a b : State} {future : LiveMask} (width : MemWidth) (rt : Reg)
    (mode : AddrMode) (allowed : permitted (.str width rt mode) = true)
    (same : RegistersAgree a b (registersRead (.str width rt mode)))
    (kept : RegistersAgree a b (future &&& (~~~registersWritten (.str width rt mode))))
    (sameMem : a.mem = b.mem)
    (aliveA : (execStr width rt mode a).status = .Running)
    (aliveB : (execStr width rt mode b).status = .Running) :
    let sa := execStr width rt mode a
    let sb := execStr width rt mode b
    sa.mem = sb.mem ∧ RegistersAgree sa sb future := by
  have addresses : AddressOperandsAgree a b mode := same.data (op := .str width rt mode)
  have eqAddr := (evalAddrMode_agrees addresses).symm
  have eqReg := same.value rt (Contains.union_left _ _)
  have alA := success_enabled aliveA
  have alB := success_enabled aliveB
  rcases ha : evalAddrMode a mode with ⟨address, wb⟩
  have hb := eqAddr.trans ha
  have access : a.mem.canWrite address width.bytes = true := by
    apply success_enabled (s := a) (message := "permission fault")
    simpa only [execStr, alA, ha, Bool.not_true, Bool.false_eq_true, ite_false] using aliveA
  have other := sameMem ▸ access
  let stored := a.mem.writeSized width address (a.readReg64 rt)
  have evalA : execStr width rt mode a = (applyWriteback (a.setMem stored) wb).advancePC := by
    simp only [execStr, ha, alA, access, Bool.not_true, Bool.false_eq_true, ite_false]
    cases wb with
    | none => rfl
    | some p => cases p; rfl
  have evalB : execStr width rt mode b = (applyWriteback (b.setMem stored) wb).advancePC := by
    simp only [execStr, hb, alB, other, access, Bool.not_true, Bool.false_eq_true, ite_false, stored, ← sameMem, ← eqReg]
    cases wb with
    | none => rfl
    | some p => cases p; rfl
  dsimp only
  rw [evalA, evalB]
  rw [str_write_mask] at kept
  have afterWB := writeback_live ha allowed (kept.replaceMemory stored stored)
  exact ⟨(mem_after_writeback (a.setMem stored) wb).trans
    (mem_after_writeback (b.setMem stored) wb).symm, afterWB.advance⟩

theorem pair_load_live {a b : State} {future : LiveMask} (w : Width) (signed : Bool) (rt rt' : Reg)
    (mode : AddrMode) (allowed : permitted (.ldp w signed rt rt' mode) = true)
    (same : RegistersAgree a b (registersRead (.ldp w signed rt rt' mode)))
    (kept : RegistersAgree a b (future &&& (~~~registersWritten (.ldp w signed rt rt' mode))))
    (sameMem : a.mem = b.mem)
    (aliveA : (execLdp w signed rt rt' mode a).status = .Running)
    (aliveB : (execLdp w signed rt rt' mode b).status = .Running) :
    let sa := execLdp w signed rt rt' mode a
    let sb := execLdp w signed rt rt' mode b
    sa.mem = sb.mem ∧ RegistersAgree sa sb future := by
  have addresses : AddressOperandsAgree a b mode := same.data (op := .ldp w signed rt rt' mode)
  have eqAddr := (evalAddrMode_agrees addresses).symm
  rw [ldp_body] at aliveA aliveB
  have alA := success_enabled aliveA
  have alB := success_enabled aliveB
  rcases ha : evalAddrMode a mode with ⟨address, wb⟩
  have hb := eqAddr.trans ha
  let size : MemWidth := if signed then .W32 else pairSize w
  let next := address + (if signed then 4#64 else pairStep w)
  let outputWidth := if signed then .W64 else w
  have access : (a.mem.canRead address size.bytes && a.mem.canRead next size.bytes) = true := by
    apply success_enabled (s := a) (message := "permission fault")
    simpa only [ha, alA, loadPairBody, Bool.not_true, Bool.false_eq_true, ite_false, size, next] using aliveA
  have other := sameMem ▸ access
  dsimp only [size, next] at access other
  let lo := a.mem.readSized size signed address
  let hi := a.mem.readSized size signed next
  have evalA : execLdp w signed rt rt' mode a =
      (((applyWriteback a wb).writeReg outputWidth rt lo).writeReg outputWidth rt' hi).advancePC := by
    rw [ldp_body]
    simp only [ha, alA, access, loadPairBody, Bool.not_true, Bool.false_eq_true, ite_false]
    cases wb with
    | none => rfl
    | some p => cases p; rfl
  have evalB : execLdp w signed rt rt' mode b =
      (((applyWriteback b wb).writeReg outputWidth rt lo).writeReg outputWidth rt' hi).advancePC := by
    rw [ldp_body]
    simp only [hb, alB, other, access, loadPairBody, Bool.not_true, Bool.false_eq_true, ite_false, ← sameMem]
    cases wb with
    | none => rfl
    | some p => cases p; rfl
  dsimp only
  rw [evalA, evalB]
  have grants : (allowedDestination rt = true ∧ allowedDestination rt' = true) ∧ allowedMode mode = true := by
    change ((allowedDestination rt && allowedDestination rt') && allowedMode mode) = true at allowed
    rwa [Bool.and_eq_true, Bool.and_eq_true] at allowed
  rw [ldp_write_mask, clear_swap, clear_swap] at kept
  have kept' : RegistersAgree a b (((future &&& ~~~reg rt') &&& ~~~reg rt) &&& ~~~writebackMask mode) := by
    have swap : ((future &&& ~~~reg rt') &&& ~~~reg rt) =
        ((future &&& ~~~reg rt) &&& ~~~reg rt') := by
      rw [BitVec.and_assoc, BitVec.and_comm (~~~reg rt') (~~~reg rt), ← BitVec.and_assoc]
    rwa [swap]
  have afterWB := writeback_live ha grants.2 kept'
  have first := afterWB.writeWidth rt (real_dest grants.1.1) outputWidth lo
  exact ⟨(mem_after_writeback a wb).trans (sameMem.trans (mem_after_writeback b wb).symm),
    (first.writeWidth rt' (real_dest grants.1.2) outputWidth hi).advance⟩

theorem pair_store_live {a b : State} {future : LiveMask} (w : Width) (rt rt' : Reg)
    (mode : AddrMode) (allowed : permitted (.stp w rt rt' mode) = true)
    (same : RegistersAgree a b (registersRead (.stp w rt rt' mode)))
    (kept : RegistersAgree a b (future &&& (~~~registersWritten (.stp w rt rt' mode))))
    (sameMem : a.mem = b.mem)
    (aliveA : (execStp w rt rt' mode a).status = .Running)
    (aliveB : (execStp w rt rt' mode b).status = .Running) :
    let sa := execStp w rt rt' mode a
    let sb := execStp w rt rt' mode b
    sa.mem = sb.mem ∧ RegistersAgree sa sb future := by
  have addresses : AddressOperandsAgree a b mode := same.data (op := .stp w rt rt' mode)
  have eqAddr := (evalAddrMode_agrees addresses).symm
  have first := same.narrow (Contains.union_left _ _)
  have eqLo := first.value rt (Contains.union_left _ _)
  have eqHi := first.value rt' (Contains.union_right _ _)
  rw [stp_body] at aliveA aliveB
  have alA := success_enabled aliveA
  have alB := success_enabled aliveB
  rcases ha : evalAddrMode a mode with ⟨address, wb⟩
  have hb := eqAddr.trans ha
  let size := pairSize w
  let next := address + pairStep w
  have access : (a.mem.canWrite address size.bytes && a.mem.canWrite next size.bytes) = true := by
    apply success_enabled (s := a) (message := "permission fault")
    simpa only [ha, alA, storePairBody, Bool.not_true, Bool.false_eq_true, ite_false, size, next] using aliveA
  have other := sameMem ▸ access
  dsimp only [size, next] at access other
  let stored := (a.mem.writeSized size address (a.readReg64 rt)).writeSized size next (a.readReg64 rt')
  have evalA : execStp w rt rt' mode a = (applyWriteback (a.setMem stored) wb).advancePC := by
    rw [stp_body]
    simp only [ha, alA, access, storePairBody, Bool.not_true, Bool.false_eq_true, ite_false]
    cases wb with
    | none => rfl
    | some p => cases p; rfl
  have evalB : execStp w rt rt' mode b = (applyWriteback (b.setMem stored) wb).advancePC := by
    rw [stp_body]
    simp only [hb, alB, other, access, storePairBody, Bool.not_true, Bool.false_eq_true, ite_false, ← sameMem, ← eqLo, ← eqHi]
    cases wb with
    | none => rfl
    | some p => cases p; rfl
  dsimp only
  rw [evalA, evalB]
  rw [stp_write_mask] at kept
  have afterWB := writeback_live ha allowed (kept.replaceMemory stored stored)
  exact ⟨(mem_after_writeback (a.setMem stored) wb).trans
    (mem_after_writeback (b.setMem stored) wb).symm, afterWB.advance⟩


end Snappy.CompressBlock.ARM64
