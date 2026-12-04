import SnappyProofs.CompressBlock.X86_64AfterSaves
import SnappyProofs.CompressBlock.X86_64LoadInput
import SnappyProofs.CompressBlock.X86_64Return
import SnappyProofs.CompressBlock.X86_64TableSizing

namespace Snappy.CompressBlock.X86_64

open X86

private def publish (s : Cpu) : Cpu :=
  { s with
    mem := s.mem.writeSize .q s.regs.rdx s.regs.r10
    rip := s.rip + 3#64 }

private def zeroStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

private def dropSpill (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .rsp (s.regs.rsp + 8#64)
    flags := Flags.add .q s.regs.rsp 8 s.flags
    rip := s.rip + 4#64 }

set_option linter.unusedSimpArgs false in
private theorem publish_eval (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdx}) (.reg .r10), 3⟩ s = publish s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset, Value.trunc_q, publish]

set_option linter.unusedSimpArgs false in
private theorem zeroStatus_effect (s : Cpu) (live : s.ms = none) :
    let t := step zeroStatus s
    t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.rip = s.rip + 2#64 := by
  simp [zeroStatus, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set,
    Value.trunc_q, Value.writeView, Value.trunc]

set_option linter.unusedSimpArgs false in
private theorem dropSpill_eval (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ s = dropSpill s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get,
    Flags.addResult, Value.trunc_q, Value.writeView, dropSpill]

/-- The caller supplied the cursor slot address before the body, and
the local spill records that address until publication. -/
def cursorSlot (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

structure RestoredFromFrame (s t : Cpu) : Prop where
  r15 : t.regs.r15 = t.mem.readSize .q (s.regs.rsp + 8#64)
  r14 : t.regs.r14 = t.mem.readSize .q (s.regs.rsp + 16#64)
  r13 : t.regs.r13 = t.mem.readSize .q (s.regs.rsp + 24#64)
  r12 : t.regs.r12 = t.mem.readSize .q (s.regs.rsp + 32#64)
  rbp : t.regs.rbp = t.mem.readSize .q (s.regs.rsp + 40#64)
  rbx : t.regs.rbx = t.mem.readSize .q (s.regs.rsp + 48#64)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem publish_and_return {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 840#64) (live : s.ms = none)
    (cursorCode : ∀ offset < 864, ¬ ContainsByte (cursorSlot s) 8 (base + BitVec.ofNat 64 offset))
    (target : canonical ((s.mem.writeSize .q (cursorSlot s) s.regs.r10).readSize .q (s.regs.rsp + 56#64)) = true) :
    ∃ t trace, Invocation base s t 11 trace ∧ t.ms = none ∧ t.regs.rax = 0 ∧
      t.regs.rsp = s.regs.rsp + 64#64 ∧
      t.mem = s.mem.writeSize .q (cursorSlot s) s.regs.r10 ∧
      t.rip = t.mem.readSize .q (s.regs.rsp + 56#64) ∧ RestoredFromFrame s t ∧
      DataTrace (ContainsByte s.regs.rsp 64) (ContainsByte (cursorSlot s) 8) trace ∧
      (∀ known : Val → Prop,
        (∀ loc, ContainsByte s.regs.rsp 8 loc → known loc) →
        (∀ loc, ContainsByte (s.regs.rsp + 56#64) 8 loc → known loc) →
        ∃ learned, ScopedInvocation base known s t 11 trace learned ∧
          (∀ loc, known loc → learned loc) ∧ (∀ loc, ContainsByte (cursorSlot s) 8 loc → learned loc)) := by
  let loadSite : Site := ⟨840, [0x48, 0x8b, 0x14, 0x24], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩⟩
  let storeSite : Site := ⟨844, [0x4c, 0x89, 0x12], ⟨.mov .q (.mem {base := some .rdx}) (.reg .r10), 3⟩⟩
  let statusSite : Site := ⟨847, [0x31, 0xc0], zeroStatus⟩
  let dropSite : Site := ⟨849, [0x48, 0x83, 0xc4, 0x08], ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩⟩
  let cursor := loadWord s .rdx .rsp 0 4
  let written := publish cursor
  let status := step zeroStatus written
  let ready := dropSpill status
  have i0 : siteAt loadSite.offset = some loadSite := by decide +kernel
  have i1 : siteAt storeSite.offset = some storeSite := by decide +kernel
  have i2 : siteAt statusSite.offset = some statusSite := by decide +kernel
  have i3 : siteAt dropSite.offset = some dropSite := by decide +kernel
  have address : cursor.regs.rdx = cursorSlot s := by
    change s.mem.readSize .q (s.regs.rsp + 0#64) = _
    rw [BitVec.add_zero]
    rfl
  have stored : written.mem = s.mem.writeSize .q (cursorSlot s) s.regs.r10 := by
    change s.mem.writeSize .q cursor.regs.rdx s.regs.r10 = _
    rw [address]
  have afterImage : ImageLoaded base written.mem := by
    rw [stored]
    exact image_after_word_of_extent image cursorCode
  have atStore : cursor.rip = base + 844#64 := by
    change s.rip + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have atStatus : written.rip = base + 847#64 := by
    change cursor.rip + 3#64 = _
    rw [atStore, BitVec.add_assoc]
    rfl
  obtain ⟨ok, sp, sameMem, statusLive, statusPC⟩ := zeroStatus_effect written live
  have atDrop : status.rip = base + 849#64 := by rw [statusPC, atStatus, BitVec.add_assoc]; rfl
  have atRestore : ready.rip = base + 853#64 := by
    change status.rip + 4#64 = _
    rw [atDrop, BitVec.add_assoc]
    rfl
  have readyMem : ready.mem = written.mem := sameMem
  have frame : ready.regs.rsp = s.regs.rsp + 8#64 := by
    change status.regs.rsp + 8#64 = _
    rw [sp]
    rfl
  have readyImage : ImageLoaded base ready.mem := by rwa [readyMem]
  have readyTarget : canonical (ready.mem.readSize .q (ready.regs.rsp + 48#64)) = true := by
    rw [readyMem, stored, frame, BitVec.add_assoc]
    exact target
  have p0 := prefix_endpoint (s := s) (m := cursor) (site := loadSite) i0 image pc
    (by decide) live live (load_eval s .rdx .rsp 0 4 live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := cursor) (m := written) (site := storeSite) i1 image atStore
    (by decide) live live (publish_eval cursor live) (by intro bad; cases bad)
  have p2 := prefix_endpoint (s := written) (m := status) (site := statusSite) i2 afterImage atStatus
    (by decide) live statusLive rfl (by intro bad; cases bad)
  have p3 := prefix_endpoint (s := status) (m := ready) (site := dropSite) i3 (readyImage : ImageLoaded base status.mem)
    atDrop (by decide) statusLive statusLive (dropSpill_eval status statusLive) (by intro bad; cases bad)
  obtain ⟨t, rest, run, returnAddr, returnSP, memory, remainsLive, r15, r14, r13, r12, rbp, rbx, result, restTrace, restoreScope⟩ :=
    restore_registers readyImage atRestore statusLive readyTarget
  refine ⟨t, _, (p0.append (p1.append (p2.append p3))).finish run, remainsLive,
    result.trans ok, ?_, memory.trans (readyMem.trans stored), ?_, ?_, ?_, ?_⟩
  · rw [returnSP, frame, BitVec.add_assoc]
    rfl
  · rw [returnAddr, memory, frame, BitVec.add_assoc]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r15, memory, frame]
    · rw [r14, memory, frame, BitVec.add_assoc]; rfl
    · rw [r13, memory, frame, BitVec.add_assoc]; rfl
    · rw [r12, memory, frame, BitVec.add_assoc]; rfl
    · rw [rbp, memory, frame, BitVec.add_assoc]; rfl
    · rw [rbx, memory, frame, BitVec.add_assoc]; rfl
  · have restoredTrace : DataTrace (ContainsByte s.regs.rsp 64) (ContainsByte (cursorSlot s) 8) rest := by
      apply restTrace.weaken
      · rintro address ⟨i, hi, equal⟩
        refine ⟨8 + i, by omega, ?_⟩
        rw [equal, frame, ← BitVec.ofNat_add_ofNat, BitVec.add_assoc]
      · exact fun _ impossible => impossible.elim
    apply DataTrace.append
    · apply DataTrace.append
      · apply DataTrace.observation
        apply DataTrace.single
        intro i hi
        simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
        change ContainsByte s.regs.rsp 64 (s.regs.rsp + 0#64 + 0#64 + BitVec.ofNat 64 i)
        rw [BitVec.add_zero, BitVec.add_zero]
        exact ⟨i, by change i < 8 at hi; omega, rfl⟩
      apply DataTrace.append
      · apply DataTrace.observation
        apply DataTrace.single
        intro i hi
        simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
        change ContainsByte (cursorSlot s) 8 (cursor.regs.rdx + 0#64 + 0#64 + BitVec.ofNat 64 i)
        rw [address, BitVec.add_zero, BitVec.add_zero]
        exact ⟨i, hi, rfl⟩
      apply DataTrace.append
      · exact DataTrace.observation (DataTrace.empty _ _)
      exact DataTrace.observation (DataTrace.empty _ _)
    · exact restoredTrace
  · intro known spilled link
    have readSpill : DataTrace (ContainsByte s.regs.rsp 8) (ContainsByte (cursorSlot s) 8)
        (loadSite.observation s cursor) := by
      apply DataTrace.observation
      apply DataTrace.single
      intro i hi
      simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
      change ContainsByte s.regs.rsp 8 (s.regs.rsp + 0#64 + 0#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_zero, BitVec.add_zero]
      exact ⟨i, hi, rfl⟩
    have cursorStore :
        Access.write (cursorSlot s) 8 ∈ storeSite.observation cursor written := by
      unfold Site.observation Site.dataAccesses
      simp only [storeSite, readOperandAccess, List.nil_append, List.cons_append, List.mem_cons,
        Access.write.injEq, Size.bytes, Ea.addr, Ea.offset, Regs.get,
        Bool.false_eq_true, ↓reduceIte]
      have location : cursorSlot s = cursor.regs.rdx + 0#64 + 0#64 := by rw [address, BitVec.add_zero, BitVec.add_zero]
      exact .inr (.inl ⟨location, trivial⟩)
    have storeData : DataTrace (ContainsByte s.regs.rsp 8) (ContainsByte (cursorSlot s) 8)
        (storeSite.observation cursor written) := by
      apply DataTrace.observation
      apply DataTrace.single
      intro i hi
      simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
      change ContainsByte (cursorSlot s) 8 (cursor.regs.rdx + 0#64 + 0#64 + BitVec.ofNat 64 i)
      rw [address, BitVec.add_zero, BitVec.add_zero]
      exact ⟨i, hi, rfl⟩
    let initial := loadSite.observation s cursor ++ (storeSite.observation cursor written ++
      (statusSite.observation written status ++ dropSite.observation status ready))
    let learned := KnownAfter known initial
    have registered : DataTrace (ContainsByte s.regs.rsp 8) (ContainsByte (cursorSlot s) 8) initial :=
      readSpill.append (storeData.append ((DataTrace.observation (DataTrace.empty _ _)).append
        (DataTrace.observation (DataTrace.empty _ _))))
    have before : ScopedPrefix base known s ready 4 initial learned :=
      (p0.append (p1.append (p2.append p3))).scope_past_saves ⟨840, by decide, by decide, pc⟩ registered spilled
    have linkCovered : ∀ loc, ContainsByte (ready.regs.rsp + 48#64) 8 loc → learned loc := by
      intro loc member
      apply Or.inl
      apply link
      rw [frame, BitVec.add_assoc] at member
      exact member
    refine ⟨learned, before.finish (restoreScope learned linkCovered), fun _ old => .inl old, ?_⟩
    intro loc published
    apply Or.inr
    exact ⟨_, _, List.mem_append_right _ (List.mem_append_left _ cursorStore), published⟩


end Snappy.CompressBlock.X86_64
