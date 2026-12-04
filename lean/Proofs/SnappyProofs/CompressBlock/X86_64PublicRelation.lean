import SnappyProofs.CompressBlock.X86_64PublicSemantics
import SnappyProofs.UncompressBlock.X86_64Memory

namespace Snappy.CompressBlock.X86_64

open X86

def AgreeCells (known : Val → Prop) (left right : Mem) : Prop :=
  ∀ loc, known loc → left.read loc = right.read loc

def EquivRegisters (keep : GPR → Prop) (left right : Regs) : Prop :=
  ∀ r, keep r → left.get r = right.get r

theorem registerComparison {s t : Cpu} {regs : List GPR} {r : GPR} (size : Size)
    (known : r ∈ regs) (agree : AgreeRegs regs s t) :
    s.getReg size r = t.getReg size r := by
  change Value.trunc size (s.regs.get r) = Value.trunc size (t.regs.get r)
  rw [agree r known]

theorem equal_register_view {size : Size} {dst : GPR} {s t : Cpu} {value : Val}
    (keeps : size = .b ∨ size = .w → s.regs.get dst = t.regs.get dst) :
    Value.writeView size (s.regs.get dst) value = Value.writeView size (t.regs.get dst) value := by
  cases size with
  | b =>
    rw [keeps (.inl rfl)]
  | w =>
    rw [keeps (.inr rfl)]
  | d | q => rfl

theorem registerOutput_equiv {keep : GPR → Prop} {size : Size} {dst : GPR} {s t : Cpu}
    {left right nextLeft nextRight : Val}
    (value : left = right)
    (registrar : size = .b ∨ size = .w → s.regs.get dst = t.regs.get dst)
    (other : ∀ r, keep r → r ≠ dst → s.regs.get r = t.regs.get r) :
    EquivRegisters keep (registerOutput size dst left nextLeft s).regs
      (registerOutput size dst right nextRight t).regs := by
  intro r used
  unfold registerOutput
  by_cases altered : r = dst
  · subst r
    rw [Regs.get_set_same, Regs.get_set_same, value]
    exact equal_register_view registrar
  · rw [Regs.get_set_ne _ _ _ _ (Ne.symm altered), Regs.get_set_ne _ _ _ _ (Ne.symm altered)]
    exact other r used altered

theorem AgreeCells.write_same {reads : Val → Prop} {m n : Mem} {address value : Val} {bytes : Nat}
    (before : AgreeCells reads m n) :
    AgreeCells reads (m.writeN address value bytes) (n.writeN address value bytes) := by
  intro addr member
  induction bytes generalizing m n address value with
  | zero => exact before addr member
  | succ left ih =>
    rw [Mem.writeN, Mem.writeN]
    apply ih
    intro place related
    by_cases written : place = address
    · subst place
      simp
    · rw [Mem.read_write_ne _ _ _ _ written, Mem.read_write_ne _ _ _ _ written]
      exact before place related

theorem AgreeCells.private_write {reads : Val → Prop} {m n : Mem} {address left right : Val} {bytes : Nat}
    (before : AgreeCells reads m n)
    (separate : ∀ loc, reads loc → ¬ContainsByte address bytes loc) :
    AgreeCells reads (m.writeN address left bytes) (n.writeN address right bytes) := by
  intro addr known
  rw [preserve_read_outside_writeN m address addr left bytes (separate addr known)]
  rw [preserve_read_outside_writeN n address addr right bytes (separate addr known)]
  exact before addr known

theorem addedReg_for_narrow {size : Size} {dst : GPR}
    (narrow : size = .b ∨ size = .w) : dst ∈ addedDestRegs size (.reg dst) := by
  rcases narrow with rfl | rfl <;> simp [addedDestRegs, operandRegs]

theorem write_post_different {keep : GPR → Prop} {s t : Cpu} {dst : GPR} {a b : Val}
    (equal : a = b) (other : ∀ r, keep r → r ≠ dst → s.regs.get r = t.regs.get r) :
    EquivRegisters keep (s.regs.set dst a) (t.regs.set dst b) := by
  intro r used
  by_cases altered : r = dst
  · subst r
    rw [Regs.get_set_same, Regs.get_set_same, equal]
  · rw [Regs.get_set_ne _ _ _ _ (Ne.symm altered), Regs.get_set_ne _ _ _ _ (Ne.symm altered)]
    exact other r used altered

theorem restore_post_skip {keep : GPR → Prop} {s t : Cpu} {dst : GPR} {a b : Val}
    (stack : s.regs.rsp = t.regs.rsp) (privateDestination : ¬keep dst)
    (other : ∀ r, keep r → r ≠ .rsp → r ≠ dst → s.regs.get r = t.regs.get r) :
    EquivRegisters keep ((s.regs.set .rsp (s.regs.rsp + 8#64)).set dst a)
      ((t.regs.set .rsp (t.regs.rsp + 8#64)).set dst b) := by
  intro r visible
  have absent : r ≠ dst := fun h => privateDestination (h ▸ visible)
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm absent), Regs.get_set_ne _ _ _ _ (Ne.symm absent)]
  by_cases atStack : r = .rsp
  · subst r
    rw [Regs.get_set_same, Regs.get_set_same, stack]
  · rw [Regs.get_set_ne _ _ _ _ (Ne.symm atStack), Regs.get_set_ne _ _ _ _ (Ne.symm atStack)]
    exact other r visible atStack absent

def EqualReadWords (site : Site) (s t : Cpu) : Prop :=
  ∀ (address : Val) (size : Size), .read address size.bytes ∈ site.dataAccesses s →
    s.mem.readSize size address = t.mem.readSize size address

theorem operandAttributes {operand : Operand} (localOnly : operand.isMem = false) :
    UnsegmentedOperand operand ∧ ∀ (s t : Cpu) (pc : Val) (size : Size), SameOperandMemory s t pc size operand := by
  cases operand with
  | mem _ => cases localOnly
  | reg _ _ | imm _ => exact ⟨trivial, fun _ _ _ _ => trivial⟩

theorem unsegmented_operand_true {o : Operand} (scope : unsegmented o = true) :
    UnsegmentedOperand o := by
  cases o with
  | imm _ | reg _ _ => trivial
  | mem ea =>
    unfold UnsegmentedOperand AddrSupported
    cases found : ea.seg with
    | none => exact found
    | some selected => simp [unsegmented, found] at scope

theorem EqualReadWords.readOperand {site : Site} {s t : Cpu} {op : Operand} {size : Size}
    (eq : EqualReadWords site s t) (unsegmentedOperand : UnsegmentedOperand op)
    (arguments : AgreeRegs (operandRegs op) s t)
    (use : ∀ ea, op = .mem ea →
      .read (ea.addr s (s.rip + BitVec.ofNat 64 site.instruction.len)) size.bytes ∈ site.dataAccesses s)
    (pc : s.rip = t.rip) :
    s.readOperand size (s.rip + BitVec.ofNat 64 site.instruction.len) op =
      t.readOperand size (t.rip + BitVec.ofNat 64 site.instruction.len) op := by
  rw [← pc]
  apply operand_value_agrees unsegmentedOperand arguments
  cases op with
  | imm _ | reg _ _ => trivial
  | mem address => exact eq _ size (use address rfl)

theorem restoredWordIgnored {known : Val → Prop} {s t : Cpu} {reg : GPR} {len : Nat}
    (equal : AgreeCells known s.mem t.mem) :
    AgreeCells known ((ScalarOp.restore reg).project len s).mem ((ScalarOp.restore reg).project len t).mem :=
  equal

def PrivateSaveSlot (op : ScalarOp) (state : Cpu) (addr : Val) : Prop :=
  match op with
  | .save _ => ContainsByte (state.regs.rsp - 8#64) 8 addr
  | _ => False

def PrivateRestore (op : ScalarOp) (reg : GPR) : Prop :=
  match op with
  | .restore dst => reg = dst
  | _ => False

def ScalarOp.readsPublic : ScalarOp → Prop
  | .restore _ => False
  | _ => True

def PublicWrite (op : ScalarOp) (len : Nat) (s : Cpu) (address : Val) : Prop :=
  match op with
  | .store size dst _ => ContainsByte (dst.addr s (s.rip + BitVec.ofNat 64 len)) size.bytes address
  | _ => False

theorem AgreeCells.new_write {m n : Mem} {address value : Val} {size : Size} :
    AgreeCells (ContainsByte address size.bytes) (m.writeSize size address value) (n.writeSize size address value) := by
  rintro location ⟨i, hi, rfl⟩
  have fit : size.bytes ≤ 8 := by cases size <;> decide
  change (m.writeN address value size.bytes).read (address + BitVec.ofNat 64 i) =
    (n.writeN address value size.bytes).read (address + BitVec.ofNat 64 i)
  rw [Snappy.UncompressBlock.X86_64.read_writeN_inside _ _ _ _ _ hi fit,
      Snappy.UncompressBlock.X86_64.read_writeN_inside _ _ _ _ _ hi fit]

structure AgreedProjection (registers : GPR → Prop) (protectedBytes newBytes : Val → Prop)
    (left right : ScalarObservation) : Prop where
  pc : left.pc = right.pc
  registers : EquivRegisters registers left.regs right.regs
  memory : AgreeCells protectedBytes left.mem right.mem
  flags : left.changedCondition = right.changedCondition
  newMemory : AgreeCells newBytes left.mem right.mem

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
theorem ScalarOp.project_public {site : Site} {op : ScalarOp} {s t : Cpu}
    {keeping : GPR → Prop} {protectedBytes : Val → Prop}
    (encoded : site.instruction.op = op.encode) (valid : op.valid = true)
    (startPC : s.rip = t.rip)
    (regs : AgreeRegs (neededRegs op.encode) s t)
    (flags : AgreeFlag (requiredCondition op.encode) s.flags t.flags)
    (keeps : ∀ r, keeping r → r ∉ replacedReg op.encode → s.regs.get r = t.regs.get r)
    (privatelyRestores : ∀ r, PrivateRestore op r → ¬keeping r)
    (readWords : op.readsPublic → EqualReadWords site s t)
    (mem : AgreeCells protectedBytes s.mem t.mem)
    (privateSaves : ∀ addr, protectedBytes addr → ¬PrivateSaveSlot op s addr) :
    AgreedProjection keeping protectedBytes (PublicWrite op site.instruction.len s) (op.project site.instruction.len s)
      (op.project site.instruction.len t) := by
  let len := site.instruction.len
  let x := s.rip + BitVec.ofNat 64 len
  let y := t.rip + BitVec.ofNat 64 len
  have sameNext : x = y := congrArg (· + BitVec.ofNat 64 len) startPC
  have need (r : GPR) (used : r ∈ neededRegs op.encode) : s.regs.get r = t.regs.get r := regs r used
  have fromOperand (reg : GPR) (size : Size) (used : reg ∈ neededRegs op.encode) :
      s.getReg size reg = t.getReg size reg := registerComparison size used regs
  have unchanged (none : replacedReg op.encode = []) : EquivRegisters keeping s.regs t.regs :=
    fun r visible => keeps r visible (by rw [none]; exact List.not_mem_nil)
  have justOne (dst : GPR) (replaced : replacedReg op.encode = [dst]) :
      ∀ r, keeping r → r ≠ dst → s.regs.get r = t.regs.get r := by
    intro r visible unaffected
    apply keeps r visible
    rw [replaced, List.mem_singleton]
    exact unaffected
  have observeOperand (source : Operand) (size : Size) (isPublic : op.readsPublic)
      (seg : UnsegmentedOperand source)
      (required : ∀ r ∈ operandRegs source, r ∈ neededRegs op.encode)
      (observed : ∀ ea, source = .mem ea → .read (ea.addr s x) size.bytes ∈ site.dataAccesses s) :
      s.readOperand size x source = t.readOperand size y source :=
    (readWords isPublic).readOperand seg (fun r used => regs r (required r used)) observed startPC
  have nonMemory (source : Operand) (size : Size) (isPublic : op.readsPublic)
      (localOnly : source.isMem = false)
      (required : ∀ r ∈ operandRegs source, r ∈ neededRegs op.encode) :
      s.readOperand size x source = t.readOperand size y source := by
    apply observeOperand source size isPublic (operandAttributes localOnly).1 required
    intro ea isMem
    rw [isMem] at localOnly
    cases localOnly
  have destination (size : Size) (dst : GPR)
      (required : ∀ r ∈ addedDestRegs size (.reg dst), r ∈ neededRegs op.encode) :
      size = .b ∨ size = .w → s.regs.get dst = t.regs.get dst :=
    fun narrow => need dst (required dst (addedReg_for_narrow narrow))
  cases op with
  | move size dst src =>
    have arg : ∀ r ∈ operandRegs src, r ∈ neededRegs (.move size dst src : ScalarOp).encode := by
      intro r h
      exact List.mem_append_right _ h
    have segment : UnsegmentedOperand src := by
      cases src with
      | mem ea => exact unsegmented_operand_true (o := .mem ea) valid
      | _ => trivial
    have value := observeOperand src size trivial segment arg (by
      intro ea eq
      rw [eq] at encoded
      simp [Site.dataAccesses, encoded, ScalarOp.encode, readOperandAccess, x, len])
    exact ⟨sameNext, registerOutput_equiv value
      (destination size dst (fun r known => List.mem_append_left _ known)) (justOne dst rfl), mem, rfl, fun _ impossible => impossible.elim⟩
  | store size ea src =>
    obtain ⟨segment, localOnly⟩ := Bool.and_eq_true_iff.mp valid
    have arg : ∀ r ∈ operandRegs src, r ∈ neededRegs (.store size ea src : ScalarOp).encode := by
      intro r h
      exact List.mem_append_right _ h
    have value := nonMemory src size trivial (by simpa using localOnly) arg
    have address : ea.addr s x = ea.addr t y := by
      rw [← sameNext]
      apply ea_same_address (unsegmented_operand_true (o := .mem ea) segment)
      intro r known
      have used : r ∈ addedDestRegs size (.mem ea) := by cases size <;> exact known
      exact need r (List.mem_append_left _ used)
    refine ⟨sameNext, unchanged rfl, ?_, rfl, ?_⟩
    · change AgreeCells _ (s.mem.writeSize size (ea.addr s x) (s.readOperand size x src))
        (t.mem.writeSize size (ea.addr t y) (t.readOperand size y src))
      rw [← address, ← value]
      exact mem.write_same
    · change AgreeCells (ContainsByte (ea.addr s x) size.bytes)
        (s.mem.writeSize size (ea.addr s x) (s.readOperand size x src))
        (t.mem.writeSize size (ea.addr t y) (t.readOperand size y src))
      rw [← address, ← value]
      exact AgreeCells.new_write
  | extend ds ss dst src =>
    have arg : ∀ r ∈ operandRegs src, r ∈ neededRegs (.extend ds ss dst src : ScalarOp).encode := by
      intro r h
      exact List.mem_append_right _ h
    have segment : UnsegmentedOperand src := by
      cases src with
      | mem ea => exact unsegmented_operand_true (o := .mem ea) valid
      | _ => trivial
    have value := observeOperand src ss trivial segment arg (by
      intro ea eq
      rw [eq] at encoded
      simp [Site.dataAccesses, encoded, ScalarOp.encode, readOperandAccess, x, len])
    exact ⟨sameNext, registerOutput_equiv (congrArg (Value.zext ss) value)
      (destination ds dst (fun r known => List.mem_append_left _ known)) (justOne dst rfl), mem, rfl, fun _ impossible => impossible.elim⟩
  | add size dst src =>
    have sameDst := fromOperand dst size (by simp [ScalarOp.encode, neededRegs, operandRegs])
    have sameSrc := nonMemory src size trivial (by simpa [ScalarOp.valid] using valid) (fun _ member => List.mem_append_right _ member)
    have value : Flags.addResult size (s.getReg size dst) (s.readOperand size x src) =
        Flags.addResult size (t.getReg size dst) (t.readOperand size y src) := by rw [sameDst, sameSrc]
    exact ⟨sameNext, registerOutput_equiv value (fun _ => need dst (by simp [ScalarOp.encode, neededRegs, operandRegs]))
      (justOne dst rfl), mem, rfl, fun _ impossible => impossible.elim⟩
  | sub size dst src =>
    have sameDst := fromOperand dst size (by simp [ScalarOp.encode, neededRegs, operandRegs])
    have sameSrc := nonMemory src size trivial (by simpa [ScalarOp.valid] using valid) (fun _ member => List.mem_append_right _ member)
    have value : Flags.subResult size (s.getReg size dst) (s.readOperand size x src) =
        Flags.subResult size (t.getReg size dst) (t.readOperand size y src) := by rw [sameDst, sameSrc]
    exact ⟨sameNext, registerOutput_equiv value (fun _ => need dst (by simp [ScalarOp.encode, neededRegs, operandRegs]))
      (justOne dst rfl), mem, rfl, fun _ impossible => impossible.elim⟩
  | bitOr size dst src =>
    have sameDst := fromOperand dst size (by simp [ScalarOp.encode, neededRegs, operandRegs])
    have sameSrc := nonMemory src size trivial (by simpa [ScalarOp.valid] using valid) (fun _ member => List.mem_append_right _ member)
    have value : Value.trunc size (s.getReg size dst ||| s.readOperand size x src) =
        Value.trunc size (t.getReg size dst ||| t.readOperand size y src) := by rw [sameDst, sameSrc]
    exact ⟨sameNext, registerOutput_equiv value (fun _ => need dst (by simp [ScalarOp.encode, neededRegs, operandRegs]))
      (justOne dst rfl), mem, rfl, fun _ impossible => impossible.elim⟩
  | zero dst =>
    exact ⟨sameNext, registerOutput_equiv rfl (fun bad => by cases bad with | inl h => cases h | inr h => cases h)
      (justOne dst rfl), mem, rfl, fun _ impossible => impossible.elim⟩
  | compare size lhs rhs =>
    have leftSeg := unsegmented_operand_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
    have rightSeg := unsegmented_operand_true (Bool.and_eq_true_iff.mp valid).2
    have left := observeOperand lhs size trivial leftSeg (fun _ h => List.mem_append_left _ h) (by
      intro address equal
      rw [equal] at encoded
      simp [Site.dataAccesses, encoded, ScalarOp.encode, readOperandAccess, x, len])
    have right := observeOperand rhs size trivial rightSeg (fun _ h => List.mem_append_right _ h) (by
      intro address equal
      rw [equal] at encoded
      simp [Site.dataAccesses, encoded, ScalarOp.encode, readOperandAccess, x, len])
    refine ⟨sameNext, unchanged rfl, mem, ?_, fun _ impossible => impossible.elim⟩
    unfold ScalarOp.project
    change some ((Flags.sub size (s.readOperand size x lhs) (s.readOperand size x rhs) default).cf,
      (Flags.sub size (s.readOperand size x lhs) (s.readOperand size x rhs) default).zf) = _
    rw [left, right]
  | test size lhs rhs =>
    have left := fromOperand lhs size (by simp [ScalarOp.encode, neededRegs, operandRegs])
    have right := fromOperand rhs size (by simp [ScalarOp.encode, neededRegs, operandRegs])
    refine ⟨sameNext, unchanged rfl, mem, ?_, fun _ impossible => impossible.elim⟩
    simp only [ScalarOp.project, left, right]
  | inc size dst =>
    have same := fromOperand dst size (by simp [ScalarOp.encode, neededRegs, operandRegs])
    exact ⟨sameNext, registerOutput_equiv (congrArg (fun v => Flags.addResult size v 1) same)
      (fun _ => need dst (by simp [ScalarOp.encode, neededRegs, operandRegs])) (justOne dst rfl), mem, rfl, fun _ impossible => impossible.elim⟩
  | dec size dst =>
    have same := fromOperand dst size (by simp [ScalarOp.encode, neededRegs, operandRegs])
    exact ⟨sameNext, registerOutput_equiv (congrArg (fun v => Flags.subResult size v 1) same)
      (fun _ => need dst (by simp [ScalarOp.encode, neededRegs, operandRegs])) (justOne dst rfl), mem, rfl, fun _ impossible => impossible.elim⟩
  | shift left size dst amt =>
    have same := fromOperand dst size (by simp [ScalarOp.encode, neededRegs, operandRegs])
    have count : shiftAmount s amt = shiftAmount t amt := by
      cases amt with
      | imm8 _ => rfl
      | cl =>
        exact congrArg (fun value : Val => value.setWidth 8)
          (fromOperand .rcx .b (by
            change .rcx ∈ [dst] ++ (if (.cl : ShiftAmt) == .cl then [.rcx] else [])
            exact List.mem_append_right [dst] (show GPR.rcx ∈ [.rcx] from List.Mem.head _)))
    have shifted : (if left then Value.trunc size (s.getReg size dst <<< Flags.shiftCount size (shiftAmount s amt))
        else Value.trunc size (s.getReg size dst) >>> Flags.shiftCount size (shiftAmount s amt)) =
      (if left then Value.trunc size (t.getReg size dst <<< Flags.shiftCount size (shiftAmount t amt))
        else Value.trunc size (t.getReg size dst) >>> Flags.shiftCount size (shiftAmount t amt)) := by rw [same, count]
    exact ⟨sameNext, registerOutput_equiv shifted
      (fun _ => need dst (by simp [ScalarOp.encode, neededRegs, operandRegs])) (justOne dst rfl), mem, rfl, fun _ impossible => impossible.elim⟩
  | address size dst ea =>
    have value : ea.offset s x = ea.offset t y := by
      rw [← sameNext]
      exact ea_same_offset fun r used => need r (List.mem_append_right _ used)
    exact ⟨sameNext, registerOutput_equiv value
      (destination size dst (fun _ known => List.mem_append_left _ known)) (justOne dst rfl), mem, rfl, fun _ impossible => impossible.elim⟩
  | imul size dst src value =>
    have same := fromOperand src size (by simp [ScalarOp.encode, neededRegs, operandRegs])
    exact ⟨sameNext, registerOutput_equiv (congrArg (fun v => (Value.imulPair size v (Value.trunc size value)).1) same)
      (destination size dst (fun _ known => List.mem_append_left _ known)) (justOne dst rfl), mem, rfl, fun _ impossible => impossible.elim⟩
  | save reg =>
    have stack : s.regs.rsp = t.regs.rsp := need .rsp (by simp [ScalarOp.encode, neededRegs])
    refine ⟨sameNext, write_post_different (congrArg (· - 8#64) stack) (justOne .rsp rfl), ?_, rfl, fun _ impossible => impossible.elim⟩
    change AgreeCells _ (s.mem.writeSize .q (s.regs.rsp - 8#64) (s.regs.get reg))
      (t.mem.writeSize .q (t.regs.rsp - 8#64) (t.regs.get reg))
    rw [← stack]
    exact mem.private_write (fun addr hp => privateSaves addr hp)
  | restore reg =>
    have stack : s.regs.rsp = t.regs.rsp := need .rsp (by simp [ScalarOp.encode, neededRegs])
    exact ⟨sameNext, restore_post_skip stack (privatelyRestores reg rfl)
      (fun r covered first second => keeps r covered (by simp [ScalarOp.encode, replacedReg, first, second])),
        mem, rfl, fun _ impossible => impossible.elim⟩
  | jump displacement =>
    refine ⟨?_, unchanged rfl, mem, rfl, fun _ impossible => impossible.elim⟩
    simp only [ScalarOp.project, noPublicUpdate, startPC]
  | branch cc displacement =>
    have supported : cc ∈ [Cc.b, .ae, .e, .ne, .a, .be] := by cases cc <;> simp_all [ScalarOp.valid, supportedBranch]
    have condition := branch_condition_agrees supported flags
    refine ⟨?_, unchanged rfl, mem, rfl, fun _ impossible => impossible.elim⟩
    simp only [ScalarOp.project, noPublicUpdate, condition, startPC]
  | ret =>
    have stack : s.regs.rsp = t.regs.rsp := need .rsp (by simp [ScalarOp.encode, neededRegs])
    have linker : s.mem.readSize .q s.regs.rsp = t.mem.readSize .q s.regs.rsp := by
      apply readWords trivial _ .q
      simp [Site.dataAccesses, encoded, ScalarOp.encode]
    have link := linker.trans (by rw [stack])
    change AgreedProjection keeping protectedBytes (fun _ => False)
      (if canonical (s.mem.readSize .q s.regs.rsp) then
        registerOutput .q .rsp (s.regs.rsp + 8#64) (s.mem.readSize .q s.regs.rsp) s
      else noPublicUpdate s.rip s)
      (if canonical (t.mem.readSize .q t.regs.rsp) then
        registerOutput .q .rsp (t.regs.rsp + 8#64) (t.mem.readSize .q t.regs.rsp) t
      else noPublicUpdate t.rip t)
    rw [link]
    split
    · exact ⟨rfl, registerOutput_equiv (congrArg (· + 8#64) stack)
        (fun bad => by cases bad with | inl h => cases h | inr h => cases h)
        (fun r covered _ => unchanged rfl r covered), mem, rfl, fun _ impossible => impossible.elim⟩
    · exact ⟨startPC, unchanged rfl, mem, rfl, fun _ impossible => impossible.elim⟩

end Snappy.CompressBlock.X86_64
