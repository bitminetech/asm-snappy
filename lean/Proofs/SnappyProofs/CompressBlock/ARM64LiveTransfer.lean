import SnappyProofs.CompressBlock.ARM64RegMemory
import SnappyProofs.CompressBlock.ARM64ControlFlow
import SnappyProofs.CompressBlock.ARM64Effects

namespace Snappy.CompressBlock.ARM64

open Arm64

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

private theorem same_linked_opcode {base : Addr} {a b a' b' : State} {op p : Instr}
    (left : Retirement base op a a') (right : Retirement base p b b')
    (eq : a.pc = b.pc) : op = p := by
  have same := linked_site_unique base left.index right.index (left.pc.symm.trans (eq.trans right.pc))
  have decoded := left.opcode
  rw [same] at decoded
  exact Option.some.inj (decoded.symm.trans right.opcode)

private theorem step_only_registers {base : Addr} {a b : State} {op : Instr}
    (step : Retirement base op a b)
    (nowrites : ∀ r w mode, op ≠ .str w r mode)
    (nopairs : ∀ r r' w mode, op ≠ .stp w r r' mode) : b.mem = a.mem := by
  apply Memory.ext
  funext loc
  apply step.frame
  intro event observed
  cases op <;> simp [observation, dataAccess, Access.Writes] at observed ⊢
  all_goals first
  | exact (nowrites _ _ _ rfl).elim
  | exact (nopairs _ _ _ _ rfl).elim
  | (obtain rfl | rfl := observed <;> exact id)
  | (obtain rfl | rfl | rfl := observed <;> exact id)
  | (obtain rfl | rfl | rfl | rfl := observed <;> exact id)

private theorem same_branch {a b : State} {future : LiveMask}
    (h : RegistersAgree a b future) (condition : Bool) (pcA pcB : Addr) :
    RegistersAgree (if condition then a.setPC pcA else a.advancePC)
      (if condition then b.setPC pcB else b.advancePC) future := by
  cases condition
  · exact h.advance
  · exact h.setPC _ _

private theorem exec_registers {base : Addr} {op : Instr} {a b a' b' : State}
    (left : Retirement base op a a') (right : Retirement base op b b')
    (input : RegistersAgree a b (registersRead op))
    (sameMem : a.mem = b.mem) (future : LiveMask)
    (kept : RegistersAgree a b (future &&& (~~~registersWritten op))) :
    a'.mem = b'.mem ∧ RegistersAgree a' b' future := by
  have allowed := image_permitted left.index
  rw [left.opcode] at allowed
  have liveA := left.afterRunning
  have liveB := right.afterRunning
  have unchanged (none : ∀ r w mode, op ≠ .str w r mode) (pairs : ∀ r r' w mode, op ≠ .stp w r r' mode) :
      ((program base).evalInst op a).mem = ((program base).evalInst op b).mem := by
    rw [left.evaluated, right.evaluated]
    exact (step_only_registers left none pairs).trans (sameMem.trans (step_only_registers right none pairs).symm)
  rw [← left.evaluated] at liveA ⊢
  rw [← right.evaluated] at liveB ⊢
  cases op <;> try contradiction
  case ldr => exact single_load_live _ _ _ _ _ allowed input kept sameMem liveA liveB
  case ldp => exact pair_load_live _ _ _ _ _ allowed input kept sameMem liveA liveB
  case str => exact single_store_live _ _ _ allowed input kept sameMem liveA liveB
  case stp => exact pair_store_live _ _ _ _ allowed input kept sameMem liveA liveB
  case addSubImm =>
    exact ⟨unchanged (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h),
      add_imm_live _ _ _ _ _ _ allowed input kept⟩
  case addSubShift =>
    exact ⟨unchanged (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h),
      add_shift_live _ _ _ _ _ _ _ allowed input kept⟩
  case logicalImm =>
    exact ⟨unchanged (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h),
      logical_imm_live _ _ _ _ _ allowed input kept⟩
  case logicalShift =>
    exact ⟨unchanged (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h),
      logical_shift_live _ _ _ _ _ _ _ allowed input kept⟩
  case moveWide =>
    exact ⟨unchanged (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h),
      move_live _ _ _ _ _ allowed input kept⟩
  case bitfield =>
    exact ⟨unchanged (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h),
      bitfield_live _ _ _ _ _ _ allowed input kept⟩
  case dataProc2 =>
    exact ⟨unchanged (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h),
      datatwo_live _ _ _ _ _ allowed input kept⟩
  case dataProc3 =>
    exact ⟨unchanged (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h),
      datathree_live _ _ _ _ _ _ allowed input kept⟩
  all_goals
    refine ⟨unchanged (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h), ?_⟩
    have h := kept
    change RegistersAgree a b (future &&& ~~~(0#33)) at h
    rw [BitVec.not_zero, BitVec.and_allOnes] at h
    simp only [Program.evalInst, execInstWithSvc]
    first
    | exact h.setPC _ _
    | have eq := input.condition (Contains.refl _)
      simp only [eq]
      exact same_branch h _ _ _
    | have eq := input.control
      simp only [ControlOperandsAgree] at eq
      simp only [State.readReg, State.readReg32, eq]
      exact same_branch h _ _ _

private theorem mask_intersect {small large keep : LiveMask} (inside : Contains large small) :
    Contains (large &&& keep) (small &&& keep) := by
  unfold Contains at *
  rw [BitVec.and_assoc, ← BitVec.and_assoc keep large keep, BitVec.and_comm keep large,
    BitVec.and_assoc large keep keep, BitVec.and_self, ← BitVec.and_assoc, inside]

private theorem fold_union_base (items : List Nat) (start : LiveMask) :
    Contains (items.foldl (fun acc n => acc ||| liveRegisters[n]!) start) start := by
  induction items generalizing start with
  | nil => exact Contains.refl _
  | cons x xs ih =>
    exact (Contains.union_left _ _).trans (ih (start ||| liveRegisters[x]!))

private theorem fold_union_site {items : List Nat} {i : Nat} (inside : i ∈ items) (start : LiveMask) :
    Contains (items.foldl (fun acc n => acc ||| liveRegisters[n]!) start) liveRegisters[i]! := by
  induction items generalizing start with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp inside with eq | tail
    · subst i
      exact (Contains.union_right _ _).trans (fold_union_base xs (start ||| liveRegisters[x]!))
    · exact ih tail (start ||| liveRegisters[x]!)

private theorem nextAgrees {a b : State} {op : Instr} (pc : a.pc = b.pc)
    (controls : ControlOperandsAgree a b op) : nextPC a op = nextPC b op := by
  cases op <;> simp only [ControlOperandsAgree, nextPC, pc] at controls ⊢ <;> try rfl
  all_goals simp only [State.readReg, State.readReg32, controls] <;> rfl

theorem Retirement.live_transfer {base : Addr} {a b a' b' : State} {op : Instr}
    (left : Retirement base op a a') (right : Retirement base op b b')
    (pc : a.pc = b.pc) (memory : a.mem = b.mem)
    (live : RegistersAgree a b liveRegisters[left.index.val]!)
    {i : Nat} (next : i ∈ successors left.index.val op) :
    a'.pc = b'.pc ∧ a'.mem = b'.mem ∧ RegistersAgree a' b' liveRegisters[i]! := by
  have supports := (site_liveness left.opcode).2
  have head := live.narrow supports
  have input : RegistersAgree a b (registersRead op) := head.narrow (Contains.union_left _ _)
  have edges := fold_union_site next 0
  have future := head.narrow (Contains.union_right _ _)
  have kept : RegistersAgree a b (liveRegisters[i]! &&& (~~~registersWritten op)) :=
    future.narrow (mask_intersect edges)
  rw [left.nextPC, right.nextPC, nextAgrees pc input.control]
  exact ⟨rfl, exec_registers left right input memory _ kept⟩

/-- Along two invocations with the same initial memory, the certified
entry live values suffice to fix every retired instruction and memory update. -/
theorem Invocation.live_trace {base : Addr} {a a' b b' : State} {na nb : Nat} {ta tb : List Access}
    (left : Invocation base a a' na ta) (right : Invocation base b b' nb tb)
    (pc : a.pc = b.pc) (memory : a.mem = b.mem)
    (live : ∀ i : Fin Image.arm64Words.length,
      a.pc = base + BitVec.ofNat 64 (4 * i.val) → RegistersAgree a b liveRegisters[i.val]!) :
    na = nb ∧ ta = tb ∧ a'.mem = b'.mem := by
  induction left generalizing b b' nb tb with
  | returned last =>
    cases right with
    | returned ret =>
      have input := live last.index last.pc
      exact ⟨rfl, last.live_observation ret pc input,
        (step_only_registers last (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)).trans
          (memory.trans (step_only_registers ret (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)).symm)⟩
    | executed first nonret _ =>
      exact (nonret .lr (same_linked_opcode last first pc).symm).elim
  | @executed before middle final op count trace first nonret rest ih =>
    cases right with
    | returned ret =>
      exact (nonret .lr (same_linked_opcode first ret pc)).elim
    | @executed beforeB middleB finalB opB countB traceB start _ tail =>
      have decoded := same_linked_opcode first start pc
      cases decoded
      obtain ⟨next, edge, nextA⟩ := first.nextFiniteSite nonret
      have input := live first.index first.pc
      obtain ⟨afterPC, afterMem, afterRegs⟩ := first.live_transfer start pc memory input edge
      have all : ∀ j : Fin Image.arm64Words.length,
          middle.pc = base + BitVec.ofNat 64 (4 * j.val) → RegistersAgree middle middleB liveRegisters[j.val]! := by
        intro j h
        rw [linked_site_unique base j next (h.symm.trans nextA)]
        exact afterRegs
      obtain ⟨hCount, hTrace, hMem⟩ := ih tail afterPC afterMem all
      refine ⟨congrArg (· + 1) hCount, ?_, hMem⟩
      rw [first.live_observation start pc input, hTrace]

end Snappy.CompressBlock.ARM64
