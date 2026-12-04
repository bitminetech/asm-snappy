import LeanRV64D.InstsEnd

/-! Register and retirement facts over the pinned Sail RV64 sequential machine.
The register-view proofs are adapted from asm-crypto's Sail scalar model. -/

noncomputable section

namespace SnappyProofs.RISCV64Scalar

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

set_option linter.unusedSimpArgs false

abbrev Addr := BitVec 64
abbrev Reg := BitVec 5

structure CPU where
  pc : Addr
  gprs : Reg → Addr

def CPU.reg (s : CPU) (r : Reg) : Addr :=
  if r = 0 then 0 else s.gprs r

def CPU.put (s : CPU) (r : Reg) (value : Addr) : CPU :=
  { s with gprs := fun i => if i = r then value else s.gprs i }

@[simp] theorem reg_zero (s : CPU) : s.reg 0 = 0 := by
  simp [CPU.reg]

theorem pc_put (s : CPU) (r : Reg) (v : Addr) : (s.put r v).pc = s.pc := rfl

theorem reg_put (s : CPU) (d r : Reg) (v : Addr) :
    (s.put d v).reg r = if r = 0 then 0 else if r = d then v else s.reg r := by
  by_cases h : r = 0#5 <;> simp [CPU.reg, CPU.put, h]

abbrev RegisterMachine := SequentialState RegisterType trivialChoiceSource

private abbrev Gpr := {r : Register // RegisterType r = Addr}

/-- x0 has no backing storage. Its index uses a dummy key and is handled before
any register-map access. -/
private def gpr (r : Reg) : Gpr :=
  match r.toNat with
  | 0 => ⟨.misa, rfl⟩
  | 1 => ⟨.x1, rfl⟩
  | 2 => ⟨.x2, rfl⟩
  | 3 => ⟨.x3, rfl⟩
  | 4 => ⟨.x4, rfl⟩
  | 5 => ⟨.x5, rfl⟩
  | 6 => ⟨.x6, rfl⟩
  | 7 => ⟨.x7, rfl⟩
  | 8 => ⟨.x8, rfl⟩
  | 9 => ⟨.x9, rfl⟩
  | 10 => ⟨.x10, rfl⟩
  | 11 => ⟨.x11, rfl⟩
  | 12 => ⟨.x12, rfl⟩
  | 13 => ⟨.x13, rfl⟩
  | 14 => ⟨.x14, rfl⟩
  | 15 => ⟨.x15, rfl⟩
  | 16 => ⟨.x16, rfl⟩
  | 17 => ⟨.x17, rfl⟩
  | 18 => ⟨.x18, rfl⟩
  | 19 => ⟨.x19, rfl⟩
  | 20 => ⟨.x20, rfl⟩
  | 21 => ⟨.x21, rfl⟩
  | 22 => ⟨.x22, rfl⟩
  | 23 => ⟨.x23, rfl⟩
  | 24 => ⟨.x24, rfl⟩
  | 25 => ⟨.x25, rfl⟩
  | 26 => ⟨.x26, rfl⟩
  | 27 => ⟨.x27, rfl⟩
  | 28 => ⟨.x28, rfl⟩
  | 29 => ⟨.x29, rfl⟩
  | 30 => ⟨.x30, rfl⟩
  | _ => ⟨.x31, rfl⟩

private def gprIndex : Register → Reg
  | .x1 => 1
  | .x2 => 2
  | .x3 => 3
  | .x4 => 4
  | .x5 => 5
  | .x6 => 6
  | .x7 => 7
  | .x8 => 8
  | .x9 => 9
  | .x10 => 10
  | .x11 => 11
  | .x12 => 12
  | .x13 => 13
  | .x14 => 14
  | .x15 => 15
  | .x16 => 16
  | .x17 => 17
  | .x18 => 18
  | .x19 => 19
  | .x20 => 20
  | .x21 => 21
  | .x22 => 22
  | .x23 => 23
  | .x24 => 24
  | .x25 => 25
  | .x26 => 26
  | .x27 => 27
  | .x28 => 28
  | .x29 => 29
  | .x30 => 30
  | .x31 => 31
  | _ => 0

private theorem forall_reg {P : Reg → Prop}
    (h : ∀ n : Nat, n < 32 → P (BitVec.ofNat 5 n)) (r : Reg) : P r := by
  simpa using h r.toNat r.isLt

private theorem gpr_index (r : Reg) : gprIndex (gpr r).val = r := by
  refine forall_reg (P := fun r => gprIndex (gpr r).val = r) ?_ r
  intro n hn
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem gpr_injective {r s : Reg} (h : (gpr r).val = (gpr s).val) : r = s := by
  simpa only [gpr_index] using congrArg gprIndex h

private theorem gpr_ne_pc (r : Reg) : (gpr r).val ≠ .PC := by
  refine forall_reg (P := fun r => (gpr r).val ≠ .PC) ?_ r
  intro n hn
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem gpr_ne_nextPC (r : Reg) : (gpr r).val ≠ .nextPC := by
  refine forall_reg (P := fun r => (gpr r).val ≠ .nextPC) ?_ r
  intro n hn
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Architectural x0 reads as zero, independently of the Sail register map. -/
def readGpr (m : RegisterMachine) (r : Reg) : Option Addr :=
  if r = 0 then some 0 else (m.regs.get? (gpr r).val).map (cast (gpr r).property)

/-- The architectural view of the Sail PC and integer registers. -/
structure RegistersAgree (m : RegisterMachine) (s : CPU) : Prop where
  pc : m.regs.get? .PC = some s.pc
  gprs : ∀ r, readGpr m r = some (s.reg r)

/-- The exact Sail state after a successful integer register write. -/
def writeGpr (m : RegisterMachine) (r : Reg) (v : Addr) : RegisterMachine :=
  if r = 0 then m else
    { m with regs := m.regs.insert (gpr r).val (cast (gpr r).property.symm v) }

@[simp] theorem readGpr_zero (m : RegisterMachine) : readGpr m 0 = some 0 := by
  simp [readGpr]

theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : RegisterMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : RegisterMachine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

theorem run_pure {α : Type} (a : α) (m : RegisterMachine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem run_readRegister (m : RegisterMachine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM RegisterMachine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

theorem run_readGpr (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s) (r : Reg) :
    (rX_bits (.Regidx r)).run m = .ok (s.reg r) m := by
  refine (forall_reg (P := fun r => readGpr m r = some (s.reg r) →
    (rX_bits (.Regidx r)).run m = .ok (s.reg r) m) ?_ r) (h.gprs r)
  intro n hn
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _
    change (rX_bits (.Regidx 0)).run m = .ok (s.reg 0) m
    rw [reg_zero]
    rfl
  all_goals
    intro hx
    simp [readGpr, gpr] at hx
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_bind, run_pure, run_map]
    first
    | exact run_readRegister _ _ _ hx
    | obtain ⟨value, lookup, agrees⟩ := hx
      apply run_readRegister
      change value = _ at agrees
      exact agrees ▸ lookup

theorem run_writeGpr (m : RegisterMachine) (r : Reg) (v : Addr) :
    (wX_bits (.Regidx r) v).run m = .ok () (writeGpr m r v) := by
  refine forall_reg (P := fun r =>
    (wX_bits (.Regidx r) v).run m = .ok () (writeGpr m r v)) ?_ r
  intro n hn
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem get_insert_other
    (m : RegisterMachine) (a b : Register) (v : RegisterType a) (h : a ≠ b) :
    (m.regs.insert a v).get? b = m.regs.get? b := by
  rw [Std.ExtDHashMap.get?_insert]
  simp [h]

@[simp] theorem writeGpr_mem (m : RegisterMachine) (r : Reg) (v : Addr) :
    (writeGpr m r v).mem = m.mem := by
  simp [writeGpr]
  split <;> rfl

theorem RegistersAgree.put {m : RegisterMachine} {s : CPU}
    (h : RegistersAgree m s) (d : Reg) (v : Addr) :
    RegistersAgree (writeGpr m d v) (s.put d v) := by
  constructor
  · rw [pc_put]
    unfold writeGpr
    split
    · exact h.pc
    · exact (get_insert_other m _ _ _ (gpr_ne_pc d)).trans h.pc
  · intro r
    rw [reg_put]
    by_cases hz : r = 0#5
    · simp [readGpr, hz]
    by_cases hr : r = d
    · subst r
      simp [readGpr, writeGpr, hz]
    by_cases hd : d = 0#5
    · simpa [writeGpr, hd, hz, hr] using h.gprs r
    · change r ≠ (0 : Reg) at hz
      change d ≠ (0 : Reg) at hd
      have hkey : (gpr d).val ≠ (gpr r).val := fun e => hr (gpr_injective e).symm
      simpa only [writeGpr, ite_eq_right hd, readGpr, ite_eq_right hz, ite_eq_right hr,
        get_insert_other m _ _ _ hkey] using h.gprs r

/-- The state update performed by Sail's `set_next_pc`. -/
def setNextPC (m : RegisterMachine) (value : Addr) : RegisterMachine :=
  { m with regs := m.regs.insert .nextPC value }

/-- The state update performed by Sail's `tick_pc`. -/
def setPC (m : RegisterMachine) (value : Addr) : RegisterMachine :=
  { m with regs := m.regs.insert .PC value }

theorem RegistersAgree.next {m : RegisterMachine} {s : CPU}
    (h : RegistersAgree m s) (value : Addr) : RegistersAgree (setNextPC m value) s := by
  constructor
  · exact (get_insert_other m _ _ _ (by decide : Register.nextPC ≠ .PC)).trans h.pc
  · intro r
    simpa only [readGpr, setNextPC,
      get_insert_other m _ _ _ (Ne.symm (gpr_ne_nextPC r))] using h.gprs r

theorem RegistersAgree.setPC {m : RegisterMachine} {s : CPU}
    (h : RegistersAgree m s) (value : Addr) :
    RegistersAgree (setPC m value) { s with pc := value } := by
  constructor
  · exact Std.ExtDHashMap.get?_insert_self
  · intro r
    simpa only [readGpr, SnappyProofs.RISCV64Scalar.setPC, CPU.reg,
      get_insert_other m _ _ _ (Ne.symm (gpr_ne_pc r))] using h.gprs r

theorem run_get_arch_pc (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s) :
    (get_arch_pc ()).run m = .ok s.pc m :=
  run_readRegister m .PC _ h.pc

theorem run_set_next_pc (m : RegisterMachine) (value : Addr) :
    (set_next_pc value).run m = .ok () (setNextPC m value) := rfl

theorem run_tick_pc (m : RegisterMachine) (value : Addr)
    (h : m.regs.get? .nextPC = some value) :
    (tick_pc ()).run m = .ok () (setPC m value) := by
  unfold tick_pc
  rw [run_bind, run_readRegister m .nextPC value h]
  simp only [run_bind]
  have hw : (LeanRV64D.writeReg .PC value).run m = .ok PUnit.unit (setPC m value) := rfl
  rw [hw]
  simp only
  rw [run_readRegister (setPC m value) .PC value Std.ExtDHashMap.get?_insert_self]
  rfl

@[simp] theorem lookup_setNextPC (m : RegisterMachine) (value : Addr) :
    (setNextPC m value).regs.get? .nextPC = some value :=
  Std.ExtDHashMap.get?_insert_self

@[simp] theorem lookup_writeGpr_nextPC (m : RegisterMachine) (d : Reg) (v : Addr) :
    (writeGpr m d v).regs.get? .nextPC = m.regs.get? .nextPC := by
  unfold writeGpr
  split
  · rfl
  · exact get_insert_other m _ _ _ (gpr_ne_nextPC d)


local macro "runAlu " h:term : tactic =>
  `(tactic| simp [run_bind, run_map, run_pure, run_readGpr _ _ $h, run_writeGpr, RETIRE_SUCCESS,
    sign_extend, Sail.BitVec.signExtend, get_arch_pc, run_readRegister _ .PC _ ($h).pc])

private theorem setWidth_bool (b : Bool) :
    (bool_bit_forwards b).setWidth 64 = if b then 1 else 0 := by
  cases b <;> rfl

theorem run_RTYPE (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d x y : Reg) (op : rop) :
    let a := s.reg x
    let b := s.reg y
    let value : Addr :=
      match op with
      | .ADD => a + b
      | .SUB => a - b
      | .AND => a &&& b
      | .OR => a ||| b
      | .XOR => a ^^^ b
      | .SLT => if a.toInt < b.toInt then 1 else 0
      | .SLTU => if a.toNat < b.toNat then 1 else 0
      | .SLL => a <<< (b.setWidth 6).toNat
      | .SRL => a >>> (b.setWidth 6).toNat
      | .SRA => a.sshiftRight (b.setWidth 6).toNat
    (execute_RTYPE (.Regidx y) (.Regidx x) (.Regidx d) op).run m =
      .ok (.Retire_Success ()) (writeGpr m d value) := by
  cases op <;> unfold execute_RTYPE <;> runAlu h
  all_goals
    try simp [zopz0zI_s, zopz0zI_u, Sail.BitVec.toNatInt, bool_to_bit, zero_extend,
      Sail.BitVec.zeroExtend, setWidth_bool, shift_bits_right_arith, Sail.BitVec.extractLsb,
      Sail.shift_bits_left, Sail.shift_bits_right, LeanRV64D.Functions.log2_xlen]
    <;> rfl
theorem run_ITYPE (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d x : Reg) (imm : BitVec 12) (op : iop) :
    let a := s.reg x
    let b := imm.signExtend 64
    let value : Addr :=
      match op with
      | .ADDI => a + b
      | .ANDI => a &&& b
      | .ORI => a ||| b
      | .XORI => a ^^^ b
      | .SLTI => if a.toInt < b.toInt then 1 else 0
      | .SLTIU => if a.toNat < b.toNat then 1 else 0
    (execute_ITYPE imm (.Regidx x) (.Regidx d) op).run m =
      .ok (.Retire_Success ()) (writeGpr m d value) := by
  cases op <;> unfold execute_ITYPE <;> runAlu h
  all_goals
    try simp [zopz0zI_s, zopz0zI_u, Sail.BitVec.toNatInt, bool_to_bit, zero_extend,
      Sail.BitVec.zeroExtend, setWidth_bool]

theorem run_SHIFTIOP (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d x : Reg) (count : BitVec 6) (op : sop) :
    let a := s.reg x
    let value : Addr :=
      match op with
      | .SLLI => a <<< count.toNat
      | .SRLI => a >>> count.toNat
      | .SRAI => a.sshiftRight count.toNat
    (execute_SHIFTIOP count (.Regidx x) (.Regidx d) op).run m =
      .ok (.Retire_Success ()) (writeGpr m d value) := by
  cases op <;> unfold execute_SHIFTIOP <;> runAlu h
  all_goals
    simp [Sail.shift_bits_left, Sail.shift_bits_right, shift_bits_right_arith,
      Sail.BitVec.extractLsb, BitVec.extractLsb, LeanRV64D.Functions.log2_xlen]
    <;> rfl


theorem run_bind_ok {α β : Type} (a : SailM α) (k : α → SailM β)
    (m m' : RegisterMachine) (v : α) (h : a.run m = .ok v m') :
    ((a >>= k : SailM β).run m) = (k v).run m' := by
  rw [run_bind, h]

/-- Scalar handlers selected from the original Sail instruction dispatcher.
The checked equation below binds every supported handler to that dispatcher. -/
def selectScalar : instruction → Option (SailM ExecutionResult)
  | .JAL (imm, rd) => some (execute_JAL imm rd)
  | .BTYPE (imm, rs2, rs1, op) => some (execute_BTYPE imm rs2 rs1 op)
  | .ITYPE (imm, rs1, rd, op) => some (execute_ITYPE imm rs1 rd op)
  | .UTYPE (imm, rd, op) => some (execute_UTYPE imm rd op)
  | .SHIFTIOP (shamt, rs1, rd, op) => some (execute_SHIFTIOP shamt rs1 rd op)
  | .RTYPE (rs2, rs1, rd, op) => some (execute_RTYPE rs2 rs1 rd op)
  | .RTYPEW (rs2, rs1, rd, op) => some (execute_RTYPEW rs2 rs1 rd op)
  | .MULW (rs2, rs1, rd) => some (execute_MULW rs2 rs1 rd)
  | .LOAD (imm, rs1, rd, is_unsigned, width) => some (execute_LOAD imm rs1 rd is_unsigned width)
  | .STORE (imm, rs2, rs1, width) => some (execute_STORE imm rs2 rs1 width)
  | .JALR (imm, rs1, rd) => some (execute_JALR imm rs1 rd)
  | .C_LD (uimm, rsc, rdc) => some (pure (execute_C_LD uimm rsc rdc))
  | .C_SD (uimm, rsc1, rsc2) => some (pure (execute_C_SD uimm rsc1 rsc2))
  | .C_LDSP (uimm, rd) => some (pure (execute_C_LDSP uimm rd))
  | .C_SDSP (uimm, rs) => some (pure (execute_C_SDSP uimm rs))
  | .C_ADDI (imm, rsd) => some (pure (execute_C_ADDI imm rsd))
  | .C_ADDI4SPN (rdc, imm) => some (pure (execute_C_ADDI4SPN rdc imm))
  | .C_ADDI16SP imm => some (pure (execute_C_ADDI16SP imm))
  | .C_BNEZ (imm, rs) => some (pure (execute_C_BNEZ imm rs))
  | .C_LI (imm, rd) => some (pure (execute_C_LI imm rd))
  | .C_LUI (imm, rd) => some (pure (execute_C_LUI imm rd))
  | .C_SRLI (shamt, rsd) => some (pure (execute_C_SRLI shamt rsd))
  | .C_SLLI (shamt, rsd) => some (pure (execute_C_SLLI shamt rsd))
  | .C_J imm => some (pure (execute_C_J imm))
  | .C_JR rs1 => some (pure (execute_C_JR rs1))
  | .C_MV (rd, rs2) => some (pure (execute_C_MV rd rs2))
  | .C_ADD (rsd, rs2) => some (pure (execute_C_ADD rsd rs2))
  | _ => none

theorem selectScalar_agrees (i : instruction) :
    match selectScalar i with
    | some action => action = execute i
    | none => True := by
  cases i <;> first | rfl | exact True.intro

def executeSupported (i : instruction) : SailM ExecutionResult :=
  (selectScalar i).getD (pure (.Illegal_Instruction ()))

private def expand : ExecutionResult → SailM ExecutionResult
  | .ExecuteAs i => executeSupported i
  | result => pure result

private def finishRetirement : ExecutionResult → SailM Bool
  | .Retire_Success () => (tick_pc ()) >>= fun _ => pure true
  | _ => pure false

/-- Retire an instruction under Sail's sequential PC convention. The
dispatcher and optional compressed expansion both come from Sail. -/
def retireScalar (bytes : Nat) (i : instruction) : SailM Bool :=
  get_arch_pc () >>= fun pc =>
    set_next_pc (pc + BitVec.ofNat 64 bytes) >>= fun _ =>
      executeSupported i >>= fun result => expand result >>= finishRetirement

theorem run_retireScalar (m m' : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (i : instruction) (target : Addr)
    (hrun : (executeSupported i).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.Retire_Success ()) m')
    (htarget : m'.regs.get? .nextPC = some target) :
    (retireScalar bytes i).run m = .ok true (setPC m' target) := by
  rw [retireScalar, run_bind_ok _ _ _ _ _ (run_get_arch_pc m s h)]
  rw [run_bind_ok _ _ _ _ _ (run_set_next_pc m _), run_bind_ok _ _ _ _ _ hrun]
  change ((pure (.Retire_Success ()) : SailM ExecutionResult) >>= finishRetirement).run m' = _
  rw [run_bind_ok _ _ _ _ _ (run_pure _ m')]
  change ((tick_pc ()) >>= fun _ => (pure true : SailM Bool)).run m' = _
  rw [run_bind_ok _ _ _ _ _ (run_tick_pc _ _ htarget), run_pure]

theorem run_retireScalar_expanded (m m' : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (i expanded : instruction) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.ExecuteAs expanded) (setNextPC m (s.pc + BitVec.ofNat 64 bytes)))
    (hrun : (executeSupported expanded).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.Retire_Success ()) m')
    (htarget : m'.regs.get? .nextPC = some target) :
    (retireScalar bytes i).run m = .ok true (setPC m' target) := by
  rw [retireScalar, run_bind_ok _ _ _ _ _ (run_get_arch_pc m s h)]
  rw [run_bind_ok _ _ _ _ _ (run_set_next_pc m _), run_bind_ok _ _ _ _ _ hexpand]
  change ((executeSupported expanded) >>= finishRetirement).run _ = _
  rw [run_bind_ok _ _ _ _ _ hrun]
  change ((tick_pc ()) >>= fun _ => (pure true : SailM Bool)).run m' = _
  rw [run_bind_ok _ _ _ _ _ (run_tick_pc _ _ htarget), run_pure]

theorem zca_at_misa (m : RegisterMachine) (value : Addr)
    (hmisa : m.regs.get? .misa = some value)
    (hzca : _get_Misa_C value = 1#1) :
    (currentlyEnabled .Ext_Zca).run m = .ok true m := by
  have hc : (currentlyEnabled .Ext_C).run m = .ok true m := by
    rw [currentlyEnabled.eq_def]
    simp [run_map, run_readRegister m .misa value hmisa, hzca, hartSupports,
      LeanRV64D.Functions.xlen, LeanRV64D.Functions.not]
  rw [currentlyEnabled.eq_def]
  simp [run_map, hc, hartSupports]

private theorem lift_sail {α β : Type} (a : SailM α) :
    (monadLift a : SailME β α) = ExceptT.lift a := rfl

/-- Every even target is legal for instruction alignment when the C extension
is enabled via misa.C. The Sail write is to nextPC, with retirement separate. -/
theorem run_jump_to (m : RegisterMachine) (target misaValue : Addr)
    (haligned : Sail.BitVec.access target 0 = 0#1)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1) :
    (jump_to target).run m = .ok (.Retire_Success ()) (setNextPC m target) := by
  have hc := zca_at_misa m misaValue hmisa hzca
  simp only [jump_to, ext_control_check_pc, haligned, PreSail.assert, SailME.run,
    PreSail.PreSailME.run, liftM, lift_sail, beq_self_eq_true, ite_true,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, run_map,
    run_bind, run_pure, run_set_next_pc, hc, LeanRV64D.Functions.not, RETIRE_SUCCESS,
    Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]

/-- Branch predicates as used by the compact symbolic machine. -/
def branchTaken (op : bop) (a b : Addr) : Bool :=
  match op with
  | .BEQ => a == b
  | .BNE => a != b
  | .BLTU => decide (a.toNat < b.toNat)
  | .BGEU => decide (b.toNat ≤ a.toNat)
  | .BLT => decide (a.toInt < b.toInt)
  | .BGE => decide (b.toInt ≤ a.toInt)

theorem run_BTYPE (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (x y : Reg) (imm : BitVec 13) (op : bop) (misaValue : Addr)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1) :
    (execute_BTYPE imm (.Regidx y) (.Regidx x) op).run m =
      .ok (.Retire_Success ())
        (if branchTaken op (s.reg x) (s.reg y)
          then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m _ misaValue haligned hmisa hzca
  cases op <;>
    simp [execute_BTYPE, branchTaken, run_readGpr _ _ h,
      zopz0zI_u, zopz0zKzJ_u, zopz0zI_s, zopz0zKzJ_s, BitVec.ult_eq_decide,
      Sail.BitVec.toNatInt, sign_extend, Sail.BitVec.signExtend, RETIRE_SUCCESS] <;>
    split <;> simp_all [run_readRegister _ .PC _ h.pc]

/-- The machine-mode profile disables landing-pad checks through mseccfg.MLPE. -/
theorem zicfilp_disabled_in_machine (m : RegisterMachine)
    (hpriv : m.regs.get? .cur_privilege = some .Machine)
    (hcfg : m.regs.get? .mseccfg = some 0) :
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m := by
  have hcsr : (currentlyEnabled .Ext_Zicsr).run m = .ok true m := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports]
  have hlpe : (get_xLPE .Machine).run m = .ok false m := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, run_readRegister m .mseccfg 0 hcfg, run_pure]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [run_map, hcsr, hlpe, run_readRegister m .cur_privilege .Machine hpriv, hartSupports]

theorem run_JALR (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (d x : Reg) (imm : BitVec 12) (link misaValue : Addr)
    (hlink : m.regs.get? .nextPC = some link)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1)
    (hcf : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    let target := (s.reg x + imm.signExtend 64) &&& ~~~(1 : Addr)
    (execute_JALR imm (.Regidx x) (.Regidx d)).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m target) d link) := by
  have hMask (a : Addr) : Sail.BitVec.update a 0 0#1 = a &&& ~~~(1 : Addr) := by
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.and_comm]
  have hAligned (a : Addr) : Sail.BitVec.access (a &&& ~~~(1 : Addr)) 0 = 0#1 := by
    change BitVec.ofBool ((a &&& ~~~(1 : Addr)).getLsbD 0) = 0#1
    simp
  have hJump := run_jump_to m _ misaValue (hAligned (s.reg x + imm.signExtend 64)) hmisa hzca
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by
    simp [update_elp_state, hcf]
  dsimp only
  unfold execute_JALR
  have nextPC : (get_next_pc ()).run m = .ok link m := run_readRegister _ .nextPC _ hlink
  rw [run_bind_ok _ _ _ _ _ hElp, run_bind_ok _ _ _ _ _ nextPC,
    run_bind_ok _ _ _ _ _ (run_readGpr m s h x)]
  rw [run_bind_ok _ _ _ _ _ (run_pure _ m)]
  have extendImm : sign_extend (m := 64) imm = imm.signExtend 64 := by
    simp [sign_extend, Sail.BitVec.signExtend]
  rw [hMask, extendImm, run_bind_ok _ _ _ _ _ hJump]
  first
  | rw [run_bind_ok _ _ _ _ _ (run_writeGpr _ _ _), run_pure]
  | rw [run_map, run_writeGpr]


/-- The architectural fields which scalar integer instructions never write. -/
def IsSystemRegister (r : Register) : Prop :=
  r ≠ .PC ∧ r ≠ .nextPC ∧ gprIndex r = 0

def SystemRegistersAgree (before after : RegisterMachine) : Prop :=
  ∀ r, IsSystemRegister r → after.regs.get? r = before.regs.get? r

theorem SystemRegistersAgree.trans {before middle after : RegisterMachine}
    (first : SystemRegistersAgree before middle) (rest : SystemRegistersAgree middle after) :
    SystemRegistersAgree before after :=
  fun r saved => (rest r saved).trans (first r saved)

theorem SystemRegistersAgree.writeGpr (m : RegisterMachine) (d : Reg) (value : Addr) :
    SystemRegistersAgree m (writeGpr m d value) := by
  intro r saved
  unfold SnappyProofs.RISCV64Scalar.writeGpr
  split
  · rfl
  · rename_i nonzero
    apply get_insert_other
    intro same
    apply nonzero
    rw [← gpr_index d, same]
    exact saved.2.2

theorem SystemRegistersAgree.setNextPC (m : RegisterMachine) (value : Addr) :
    SystemRegistersAgree m (setNextPC m value) := by
  intro r saved
  exact get_insert_other m _ _ _ (Ne.symm saved.2.1)

theorem SystemRegistersAgree.setPC (m : RegisterMachine) (value : Addr) :
    SystemRegistersAgree m (setPC m value) := by
  intro r saved
  exact get_insert_other m _ _ _ (Ne.symm saved.1)

@[simp] theorem setPC_mem (m : RegisterMachine) (value : Addr) :
    (setPC m value).mem = m.mem := rfl

@[simp] theorem setNextPC_mem (m : RegisterMachine) (value : Addr) :
    (setNextPC m value).mem = m.mem := rfl

def CPU.advance (s : CPU) (bytes : Nat) : CPU :=
  { s with pc := s.pc + BitVec.ofNat 64 bytes }

/-- An instruction retires according to Sail with the stated architectural
register view. All memory and system registers are preserved. -/
def RegisterRetires (m : RegisterMachine) (bytes : Nat) (i : instruction) (after : CPU) : Prop :=
  ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
    RegistersAgree m' after ∧ m'.mem = m.mem ∧ SystemRegistersAgree m m'

theorem retire_register_write (m : RegisterMachine) (s : CPU) (agree : RegistersAgree m s)
    (bytes : Nat) (i : instruction) (d : Reg) (value : Addr)
    (action : (executeSupported i).run (setNextPC m (s.advance bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.advance bytes).pc) d value)) :
    RegisterRetires m bytes i ((s.put d value).advance bytes) := by
  let pc := (s.advance bytes).pc
  let seeded := setNextPC m pc
  let changed := writeGpr seeded d value
  have target : changed.regs.get? .nextPC = some pc := by
    simp [changed, seeded]
  have execution := run_retireScalar m changed s agree bytes i pc action target
  have view := (((agree.next pc).put d value).setPC pc)
  have system := (SystemRegistersAgree.setNextPC m pc).trans
    ((SystemRegistersAgree.writeGpr seeded d value).trans (SystemRegistersAgree.setPC changed pc))
  exact ⟨setPC changed pc, execution, view, by simp [changed, seeded], system⟩

theorem retire_expanded_register_write (m : RegisterMachine) (s : CPU) (agree : RegistersAgree m s)
    (bytes : Nat) (i expanded : instruction) (d : Reg) (value : Addr)
    (redirect : (executeSupported i).run (setNextPC m (s.advance bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (s.advance bytes).pc))
    (action : (executeSupported expanded).run (setNextPC m (s.advance bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.advance bytes).pc) d value)) :
    RegisterRetires m bytes i ((s.put d value).advance bytes) := by
  let pc := (s.advance bytes).pc
  let seeded := setNextPC m pc
  let changed := writeGpr seeded d value
  have target : changed.regs.get? .nextPC = some pc := by
    simp [changed, seeded]
  have execution := run_retireScalar_expanded m changed s agree bytes i expanded pc redirect action target
  have view := (((agree.next pc).put d value).setPC pc)
  have system := (SystemRegistersAgree.setNextPC m pc).trans
    ((SystemRegistersAgree.writeGpr seeded d value).trans (SystemRegistersAgree.setPC changed pc))
  exact ⟨setPC changed pc, execution, view, by simp [changed, seeded], system⟩

end SnappyProofs.RISCV64Scalar
