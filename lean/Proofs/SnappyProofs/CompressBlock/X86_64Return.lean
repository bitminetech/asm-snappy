import SnappyProofs.CompressBlock.X86_64ScopedPrefix
import SnappyProofs.CompressBlock.X86_64DataTrace
import SnappyProofs.CompressBlock.X86_64ReturnSites
import SnappyProofs.CompressBlock.X86_64Prefix

namespace Snappy.CompressBlock.X86_64

open X86

def popState (s : Cpu) (r : GPR) (len : Nat) : Cpu :=
  { s with
    regs := (s.regs.set .rsp (s.regs.rsp + 8#64)).set r (s.mem.readSize .q s.regs.rsp)
    rip := s.rip + BitVec.ofNat 64 len }

private theorem pop_mem (s : Cpu) (r : GPR) (n : Nat) :
    (popState s r n).mem = s.mem := rfl

private theorem pop_ms (s : Cpu) (r : GPR) (n : Nat) :
    (popState s r n).ms = s.ms := rfl

def returnState (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .rsp (s.regs.rsp + 8#64)
    rip := s.mem.readSize .q s.regs.rsp }

set_option linter.unusedSimpArgs false in
theorem pop_eval (s : Cpu) (reg : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.pop .q (.reg reg), len⟩ s = popState s reg len := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.popValue, Cpu.writeOperand, Cpu.readMem, Cpu.setReg,
    Cpu.setRip, Regs.get, Value.writeView, Value.trunc_q, Size.bytes, popState]

set_option linter.unusedSimpArgs false in
theorem return_eval (s : Cpu) (len : Nat) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, len⟩ s = returnState s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, Cpu.setReg,
    Regs.get, Value.writeView, Value.trunc_q, returnState, target]

private theorem pop_at {s : Cpu} {base : Val} (site : Site) (reg : GPR) (len : Nat)
    (encoded : siteAt site.offset = some site) (instruction : site.instruction = ⟨.pop .q (.reg reg), len⟩)
    (image : ImageLoaded base s.mem) (within : site.offset < 2 ^ 64)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (live : s.ms = none) :
    ∃ trace, Prefix base s (popState s reg len) 1 trace ∧
      (popState s reg len).rip = base + BitVec.ofNat 64 (site.offset + len) ∧
      DataTrace (ContainsByte s.regs.rsp 8) (fun _ => False) trace ∧
      (∀ known, ScopedPrefix base known s (popState s reg len) 1 trace known) := by
  have computes : step site.instruction s = popState s reg len := by
    rw [instruction]
    exact pop_eval s reg len live
  have nonret : site.instruction.op ≠ .ret := by
    rw [instruction]
    intro wrong
    cases wrong
  have retired : Retirement base site s (popState s reg len) :=
    ⟨fetched_at encoded image pc within, computes, live, live⟩
  have one := Prefix.one retired nonret
  have pop : site.instruction.op = .pop .q (.reg reg) := by rw [instruction]
  refine ⟨_, one, ?_, ?_, fun known => ScopedPrefix.onePop (known := known) retired .q (.reg reg) pop⟩
  · change s.rip + BitVec.ofNat 64 len = _
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · apply DataTrace.observation
    unfold Site.dataAccesses
    rw [instruction]
    exact .single (fun i inside => ⟨i, inside, rfl⟩)

private theorem return_at {s : Cpu} {base : Val}
    (image : ImageLoaded base s.mem) (pc : s.rip = base + 863#64)
    (live : s.ms = none) (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ trace, Invocation base s (returnState s) 1 trace ∧
      DataTrace (ContainsByte s.regs.rsp 8) (fun _ => False) trace ∧
      (∀ known : Val → Prop, (∀ loc, ContainsByte s.regs.rsp 8 loc → known loc) →
        ScopedInvocation base known s (returnState s) 1 trace known) := by
  let site : Site := retEnd
  have encoded : siteAt site.offset = some site := found_retEnd
  have last : Retirement base site s (returnState s) :=
    ⟨fetched_at encoded image pc (by decide), return_eval s 1 live target, live, live⟩
  refine ⟨_, .returned last rfl, .observation (.single (fun i inside => ⟨i, inside, rfl⟩)), ?_⟩
  intro known safe
  have reads : ReadablePublic known site s := by
    intro _ address width observed i hi
    change Access.read address width ∈ [Access.read s.regs.rsp 8] at observed
    obtain ⟨rfl, rfl⟩ := Access.read.inj (List.mem_singleton.mp observed)
    exact safe _ ⟨i, hi, rfl⟩
  have privateSafe : KeepsPrivate known site s := fun _ _ bad => bad
  have kept : AvailableAfter known site s = known := by
    funext loc
    apply propext
    change (known loc ∨ False) ↔ known loc
    simp
  have proof := ScopedInvocation.returned last rfl reads privateSafe
  rw [kept] at proof
  exact proof

private def beforeReturn (s : Cpu) : Cpu :=
  popState (popState (popState (popState (popState (popState s .r15 2) .r14 2)
    .r13 2) .r12 2) .rbp 1) .rbx 1

private theorem beforeReturn_mem (s : Cpu) : (beforeReturn s).mem = s.mem := by
  simp only [beforeReturn, pop_mem]

private theorem beforeReturn_ms (s : Cpu) : (beforeReturn s).ms = s.ms := by
  simp only [beforeReturn, pop_ms]

private theorem beforeReturn_stack (s : Cpu) :
    (beforeReturn s).regs.rsp = s.regs.rsp + 48#64 := by
  change s.regs.rsp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = _
  bv_omega

private theorem widen_stack_word (t s : Cpu) (offset : Nat) (within : offset + 8 ≤ 56)
    (stack : t.regs.rsp = s.regs.rsp + BitVec.ofNat 64 offset) :
    ∀ address, ContainsByte t.regs.rsp 8 address → ContainsByte s.regs.rsp 56 address := by
  rintro address ⟨i, hi, rfl⟩
  refine ⟨offset + i, by omega, ?_⟩
  rw [stack, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem unwind_registers {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 853#64) (live : s.ms = none) :
    ∃ trace, Prefix base s (beforeReturn s) 6 trace ∧ (beforeReturn s).rip = base + 863#64 ∧
      DataTrace (ContainsByte s.regs.rsp 56) (fun _ => False) trace ∧
      (∀ known, ScopedPrefix base known s (beforeReturn s) 6 trace known) := by
  let a := popState s .r15 2
  let b := popState a .r14 2
  let c := popState b .r13 2
  let d := popState c .r12 2
  let e := popState d .rbp 1
  obtain ⟨trace0, p0, pcA, d0, scope0⟩ := pop_at (base := base) (s := s) popR15 .r15 2
    found_popR15 rfl image (by decide) pc live
  have aImage : ImageLoaded base a.mem := by
    change ImageLoaded base (popState s .r15 2).mem
    rw [pop_mem]
    exact image
  have aLive : a.ms = none := by
    change (popState s .r15 2).ms = none
    rw [pop_ms]
    exact live
  obtain ⟨trace1, p1, pcB, d1, scope1⟩ := pop_at (base := base) (s := a) popR14 .r14 2
    found_popR14 rfl aImage (by decide) pcA aLive
  have bImage : ImageLoaded base b.mem := by
    change ImageLoaded base (popState a .r14 2).mem
    rw [pop_mem]
    exact aImage
  have bLive : b.ms = none := by
    change (popState a .r14 2).ms = none
    rw [pop_ms]
    exact aLive
  obtain ⟨trace2, p2, pcC, d2, scope2⟩ := pop_at (base := base) (s := b) popR13 .r13 2
    found_popR13 rfl bImage (by decide) pcB bLive
  have cImage : ImageLoaded base c.mem := by
    change ImageLoaded base (popState b .r13 2).mem
    rw [pop_mem]
    exact bImage
  have cLive : c.ms = none := by
    change (popState b .r13 2).ms = none
    rw [pop_ms]
    exact bLive
  obtain ⟨trace3, p3, pcD, d3, scope3⟩ := pop_at (base := base) (s := c) popR12 .r12 2
    found_popR12 rfl cImage (by decide) pcC cLive
  have dImage : ImageLoaded base d.mem := by
    change ImageLoaded base (popState c .r12 2).mem
    rw [pop_mem]
    exact cImage
  have dLive : d.ms = none := by
    change (popState c .r12 2).ms = none
    rw [pop_ms]
    exact cLive
  obtain ⟨trace4, p4, pcE, d4, scope4⟩ := pop_at (base := base) (s := d) popRBP .rbp 1
    found_popRBP rfl dImage (by decide) pcD dLive
  have eImage : ImageLoaded base e.mem := by
    change ImageLoaded base (popState d .rbp 1).mem
    rw [pop_mem]
    exact dImage
  have eLive : e.ms = none := by
    change (popState d .rbp 1).ms = none
    rw [pop_ms]
    exact dLive
  obtain ⟨trace5, p5, pcF, d5, scope5⟩ := pop_at (base := base) (s := e) popRBX .rbx 1
    found_popRBX rfl eImage (by decide) pcE eLive
  have t0 := d0.weaken (widen_stack_word s s 0 (by decide) (by simp)) (fun _ impossible => impossible)
  have t1 := d1.weaken (widen_stack_word a s 8 (by decide) rfl) (fun _ impossible => impossible)
  have t2 := d2.weaken (widen_stack_word b s 16 (by decide) (by
    change s.regs.rsp + 8#64 + 8#64 = s.regs.rsp + 16#64
    bv_omega)) (fun _ impossible => impossible)
  have t3 := d3.weaken (widen_stack_word c s 24 (by decide) (by
    change s.regs.rsp + 8#64 + 8#64 + 8#64 = s.regs.rsp + 24#64
    bv_omega)) (fun _ impossible => impossible)
  have t4 := d4.weaken (widen_stack_word d s 32 (by decide) (by
    change s.regs.rsp + 8#64 + 8#64 + 8#64 + 8#64 = s.regs.rsp + 32#64
    bv_omega)) (fun _ impossible => impossible)
  have t5 := d5.weaken (widen_stack_word e s 40 (by decide) (by
    change s.regs.rsp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = s.regs.rsp + 40#64
    bv_omega)) (fun _ impossible => impossible)
  exact ⟨trace0 ++ (trace1 ++ (trace2 ++ (trace3 ++ (trace4 ++ trace5)))),
    p0.append (p1.append (p2.append (p3.append (p4.append p5)))), pcF,
    t0.append (t1.append (t2.append (t3.append (t4.append t5)))),
    fun known => (scope0 known).append ((scope1 known).append ((scope2 known).append
      ((scope3 known).append ((scope4 known).append (scope5 known)))))⟩

set_option maxRecDepth 32768 in
private theorem restored_invocation {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 853#64) (live : s.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.rsp + 48#64)) = true) :
    ∃ trace, Invocation base s (returnState (beforeReturn s)) 7 trace ∧
      DataTrace (ContainsByte s.regs.rsp 56) (fun _ => False) trace ∧
      (∀ known : Val → Prop, (∀ loc, ContainsByte (s.regs.rsp + 48#64) 8 loc → known loc) →
        ScopedInvocation base known s (returnState (beforeReturn s)) 7 trace known) := by
  obtain ⟨firstTrace, path, atReturn, observed, restoredScope⟩ := unwind_registers image pc live
  let ready := beforeReturn s
  have memory : ready.mem = s.mem := beforeReturn_mem s
  have stack : ready.regs.rsp = s.regs.rsp + 48#64 := beforeReturn_stack s
  have linkF : canonical (ready.mem.readSize .q ready.regs.rsp) = true := by
    rw [stack, memory]
    exact link
  have canFetch : ImageLoaded base ready.mem := by rw [memory]; exact image
  have readyLive : ready.ms = none := (beforeReturn_ms s).trans live
  obtain ⟨suffix, returned, retTrace, returnScope⟩ := return_at (base := base) (s := ready) canFetch atReturn readyLive linkF
  have last := retTrace.weaken (widen_stack_word ready s 48 (by decide) stack) (fun _ impossible => impossible)
  refine ⟨firstTrace ++ suffix, path.finish returned, observed.append last, ?_⟩
  intro known safe
  exact (restoredScope known).finish (returnScope known (by rw [stack]; exact safe))

private theorem returned_stack (s : Cpu) :
    (returnState (beforeReturn s)).regs.rsp = s.regs.rsp + 56#64 := by
  change (beforeReturn s).regs.rsp + 8#64 = _
  rw [beforeReturn_stack, BitVec.add_assoc]
  rfl

private theorem returned_address (s : Cpu) :
    (returnState (beforeReturn s)).rip = s.mem.readSize .q (s.regs.rsp + 48#64) := by
  change (beforeReturn s).mem.readSize .q (beforeReturn s).regs.rsp = _
  rw [beforeReturn_mem, beforeReturn_stack]

private theorem returned_r15 (s : Cpu) :
    (returnState (beforeReturn s)).regs.r15 = s.mem.readSize .q s.regs.rsp := rfl

private theorem returned_r14 (s : Cpu) :
    (returnState (beforeReturn s)).regs.r14 = s.mem.readSize .q (s.regs.rsp + 8#64) := rfl

private theorem returned_r13 (s : Cpu) :
    (returnState (beforeReturn s)).regs.r13 = s.mem.readSize .q (s.regs.rsp + 16#64) := by
  simp only [returnState, beforeReturn, popState, Regs.set, BitVec.add_assoc]
  rfl

private theorem returned_r12 (s : Cpu) :
    (returnState (beforeReturn s)).regs.r12 = s.mem.readSize .q (s.regs.rsp + 24#64) := by
  simp only [returnState, beforeReturn, popState, Regs.set, BitVec.add_assoc]
  rfl

private theorem returned_rbp (s : Cpu) :
    (returnState (beforeReturn s)).regs.rbp = s.mem.readSize .q (s.regs.rsp + 32#64) := by
  simp only [returnState, beforeReturn, popState, Regs.set, BitVec.add_assoc]
  rfl

private theorem returned_rbx (s : Cpu) :
    (returnState (beforeReturn s)).regs.rbx = s.mem.readSize .q (s.regs.rsp + 40#64) := by
  simp only [returnState, beforeReturn, popState, Regs.set, BitVec.add_assoc]
  rfl

private theorem return_mem (s : Cpu) : (returnState s).mem = s.mem := rfl
private theorem return_ms (s : Cpu) : (returnState s).ms = s.ms := rfl
private theorem return_rax (s : Cpu) : (returnState s).regs.rax = s.regs.rax := rfl

private theorem pop_rax {s : Cpu} (r : GPR) (n : Nat) (other : r ≠ .rax) :
    (popState s r n).regs.rax = s.regs.rax := by
  cases r <;> simp [popState, Regs.set] at other ⊢

private theorem returned_mem (s : Cpu) : (returnState (beforeReturn s)).mem = s.mem := by
  rw [return_mem, beforeReturn_mem]

private theorem returned_live (s : Cpu) (live : s.ms = none) :
    (returnState (beforeReturn s)).ms = none := by
  rw [return_ms, beforeReturn_ms]
  exact live

private theorem returned_rax (s : Cpu) : (returnState (beforeReturn s)).regs.rax = s.regs.rax := by
  simp only [return_rax, beforeReturn, pop_rax .rbx _ (by decide : GPR.rbx ≠ .rax),
    pop_rax .rbp _ (by decide : GPR.rbp ≠ .rax), pop_rax .r12 _ (by decide : GPR.r12 ≠ .rax),
    pop_rax .r13 _ (by decide : GPR.r13 ≠ .rax), pop_rax .r14 _ (by decide : GPR.r14 ≠ .rax),
    pop_rax .r15 _ (by decide : GPR.r15 ≠ .rax)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
/-- The actual epilogue loads the six callee-saved registers from
their stack words and returns using the caller's saved link. -/
theorem restore_registers {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 853#64) (live : s.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.rsp + 48#64)) = true) :
    ∃ final trace, Invocation base s final 7 trace ∧
      final.rip = s.mem.readSize .q (s.regs.rsp + 48#64) ∧
      final.regs.rsp = s.regs.rsp + 56#64 ∧ final.mem = s.mem ∧ final.ms = none ∧
      final.regs.r15 = s.mem.readSize .q s.regs.rsp ∧
      final.regs.r14 = s.mem.readSize .q (s.regs.rsp + 8#64) ∧
      final.regs.r13 = s.mem.readSize .q (s.regs.rsp + 16#64) ∧
      final.regs.r12 = s.mem.readSize .q (s.regs.rsp + 24#64) ∧
      final.regs.rbp = s.mem.readSize .q (s.regs.rsp + 32#64) ∧
      final.regs.rbx = s.mem.readSize .q (s.regs.rsp + 40#64) ∧ final.regs.rax = s.regs.rax ∧
      DataTrace (ContainsByte s.regs.rsp 56) (fun _ => False) trace ∧
      (∀ known : Val → Prop, (∀ loc, ContainsByte (s.regs.rsp + 48#64) 8 loc → known loc) →
        ScopedInvocation base known s final 7 trace known) := by
  obtain ⟨trace, ran, seen, returnedScope⟩ := restored_invocation image pc live link
  exact ⟨returnState (beforeReturn s), trace, ran, returned_address s, returned_stack s,
    returned_mem s, returned_live s live, returned_r15 s, returned_r14 s,
    returned_r13 s, returned_r12 s, returned_rbp s, returned_rbx s, returned_rax s, seen, returnedScope⟩

end Snappy.CompressBlock.X86_64
