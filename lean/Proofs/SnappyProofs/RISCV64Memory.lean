import Arm64.Trusted.ISA.Memory
import SnappyProofs.RISCV64Scalar

/-! RAM, data access, and fetch bridges for the pinned scalar Sail machine.
The byte view uses the existing architecture-independent memory cell operations.
The bridge is adapted from the asm-crypto Sail proof suite. -/

noncomputable section

namespace SnappyProofs.RISCV64Scalar

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

abbrev Memory := Arm64.Memory
private abbrev RAMState := RegisterMachine

set_option linter.unusedSimpArgs false

/-- At each mapped byte, the local memory and Sail's physical RAM agree. The
    local permission metadata is checked separately from the physical bytes. -/
def RAMAgrees (m : Memory) (s : RAMState) : Prop :=
  ∀ a : Addr, (m.perm a).isSome = true →
    s.mem.get? a.toNat = some (m.read8 a)

private theorem toNat_succ (a : Addr) (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem mapped_head_tail (m : Memory) (a : Addr) (n : Nat)
    (h : m.allPerm (·.isSome) a (n + 1) = true) :
    (m.perm a).isSome = true ∧ m.allPerm (·.isSome) (a + 1#64) n = true := by
  simpa [Arm64.Memory.allPerm] using h

def readValue (m : Memory) (a : Addr) : (n : Nat) → BitVec (8 * n)
  | 0 => 0
  | 1 => m.read8 a
  | n + 2 => (readValue m (a + 1#64) (n + 1)).append (m.read8 a)

private theorem readByte_run (m : Memory) (s : RAMState) (a : Addr)
    (agree : RAMAgrees m s) (mapped : (m.perm a).isSome = true) :
    (PreSail.readByte (ue := exception) a.toNat).run s = .ok (m.read8 a) s := by
  have lookup := agree a mapped
  change s.mem[a.toNat]? = some (m.read8 a) at lookup
  simp [PreSail.readByte, EStateM.run, bind, EStateM.bind, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, lookup]

theorem readBytes_ram (m : Memory) (s : RAMState) (a : Addr) (n : Nat)
    (agree : RAMAgrees m s) (within : a.toNat + n ≤ 2 ^ 64)
    (mapped : m.allPerm (·.isSome) a n = true) :
    (PreSail.readBytes (ue := exception) n a.toNat).run s =
      .ok (readValue m a n, none) s := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have mapped' := mapped_head_tail m a n mapped
    have atBase := readByte_run m s a agree mapped'.1
    change PreSail.readByte _ s = _ at atBase
    cases n with
    | zero =>
      rw [PreSail.readBytes]
      simp [EStateM.run, bind, EStateM.bind, atBase, pure, EStateM.pure, readValue]
    | succ n =>
      have next := toNat_succ a (by omega)
      have rest := ih (a + 1#64) (by omega) mapped'.2
      rw [next] at rest
      change PreSail.readBytes _ _ s = _ at rest
      rw [PreSail.readBytes]
      · simp only [EStateM.run, bind, EStateM.bind, atBase, rest]
        rfl
      · omega

private def putByte (s : RAMState) (address : Nat) (value : BitVec 8) : RAMState :=
  { s with mem := s.mem.insert address value }

private theorem writeByte_agrees (m : Memory) (s : RAMState) (a : Addr) (v : BitVec 8)
    (agree : RAMAgrees m s) : RAMAgrees (m.write8 a v) (putByte s a.toNat v) := by
  intro q mapped
  by_cases same : q = a
  · subst q
    simp [putByte, Arm64.Memory.write8, Arm64.Memory.read8]
  · have diff : q.toNat ≠ a.toNat := fun h => same (BitVec.eq_of_toNat_eq h)
    have diff' : a.toNat ≠ q.toNat := Ne.symm diff
    simpa [putByte, Std.ExtHashMap.getElem?_insert, diff, diff', Arm64.Memory.write8,
      Arm64.Memory.read8, same] using agree q (by
        simpa [Arm64.Memory.write8, Arm64.Memory.perm, same] using mapped)

def writeByteList (m : Memory) (bytes : List (Nat × BitVec 8)) : Memory :=
  bytes.foldl (fun m (a, v) => m.write8 (BitVec.ofNat 64 a) v) m

def putByteList (s : RAMState) (bytes : List (Nat × BitVec 8)) : RAMState :=
  bytes.foldl (fun s (a, v) => putByte s a v) s

private theorem writeByteList_agrees (bytes : List (Nat × BitVec 8)) (m : Memory) (s : RAMState)
    (agree : RAMAgrees m s) (within : ∀ p ∈ bytes, p.1 < 2 ^ 64) :
    RAMAgrees (writeByteList m bytes) (putByteList s bytes) := by
  induction bytes generalizing m s with
  | nil => exact agree
  | cons p bytes ih =>
    rcases p with ⟨a, v⟩
    have bound := within (a, v) List.mem_cons_self
    have step := writeByte_agrees m s (BitVec.ofNat 64 a) v agree
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at step
    exact ih _ _ step (fun p hp => within p (List.mem_cons_of_mem _ hp))

private theorem forM_writeByte (bytes : List (Nat × BitVec 8)) (s : RAMState) :
    (bytes.forM (fun (a, v) => PreSail.writeByte (ue := exception) a v)).run s =
      .ok PUnit.unit (putByteList s bytes) := by
  induction bytes generalizing s with
  | nil => rfl
  | cons p bytes ih =>
    rcases p with ⟨a, v⟩
    exact ih (putByte s a v)

/-- Bytes of a scalar value, ordered from the least significant byte. -/
def storeBytes (a : Addr) {n : Nat} (v : BitVec (8 * n)) : List (Nat × BitVec 8) :=
  List.ofFn (fun i : Fin n => (a.toNat + i.val, v.extractLsb' (8 * i.val) 8))

theorem writeBytes_ram (s : RAMState) (a : Addr) (n : Nat) (v : BitVec (8 * n)) :
    (PreSail.writeBytes (ue := exception) a.toNat v).run s =
      .ok true (putByteList s (storeBytes a v)) := by
  have h := forM_writeByte (storeBytes a v) s
  change ((storeBytes a v).forM (fun (a, v) => PreSail.writeByte a v) >>= fun _ =>
      pure true).run s = _
  simp only [EStateM.run, bind, EStateM.bind] at h ⊢
  rw [h]
  rfl

theorem storeBytes_agrees (m : Memory) (s : RAMState) (a : Addr) (n : Nat)
    (v : BitVec (8 * n)) (agree : RAMAgrees m s) (within : a.toNat + n ≤ 2 ^ 64) :
    RAMAgrees (writeByteList m (storeBytes a v)) (putByteList s (storeBytes a v)) := by
  apply writeByteList_agrees _ m s agree
  intro p hp
  rw [storeBytes, List.mem_ofFn] at hp
  obtain ⟨i, rfl⟩ := hp
  have hi := i.isLt
  dsimp
  omega

@[simp] theorem putByteList_regs (s : RAMState) (bytes : List (Nat × BitVec 8)) :
    (putByteList s bytes).regs = s.regs := by
  induction bytes generalizing s with
  | nil => rfl
  | cons p bytes ih => exact ih (putByte s p.1 p.2)

theorem readValue_one (m : Memory) (a : Addr) :
    readValue m a 1 = m.read8 a := rfl

theorem readValue_two (m : Memory) (a : Addr) :
    readValue m a 2 = m.read16 a := by
  simp [readValue, Arm64.Memory.read16]

theorem readValue_four (m : Memory) (a : Addr) :
    readValue m a 4 = m.read32 a := by
  simp [readValue, Arm64.Memory.read32, BitVec.add_assoc]

theorem readValue_eight (m : Memory) (a : Addr) :
    readValue m a 8 = m.read64 a := by
  simp [readValue, Arm64.Memory.read64, BitVec.add_assoc]

theorem read_ram_plain (m : Memory) (s : RAMState) (a : Addr) (n : Nat)
    (agree : RAMAgrees m s) (within : a.toNat + n ≤ 2 ^ 64)
    (mapped : m.allPerm (·.isSome) a n = true) :
    (Functions.read_ram .Read_plain (.Physaddr a) n false).run s =
      .ok (readValue m a n, ()) s := by
  have read := readBytes_ram m s a n agree within mapped
  simp only [EStateM.run] at read
  simp [Functions.read_ram, PreSail.sail_mem_read, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, read, Functions.default_meta]

theorem write_ram_plain (s : RAMState) (a : Addr) (n : Nat) (v : BitVec (8 * n)) :
    (Functions.write_ram .Write_plain (.Physaddr a) n v ()).run s =
      .ok true (putByteList s (storeBytes a v)) := by
  have write := writeBytes_ram s a n v
  simp only [EStateM.run] at write
  simp [Functions.write_ram, PreSail.sail_mem_write, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, write]

private theorem allPerm_mapped (m : Memory) (a : Addr) (n : Nat)
    (p : Option Arm64.Perm → Bool) (noneDenied : p none = false)
    (allowed : m.allPerm p a n = true) :
    m.allPerm (·.isSome) a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.allPerm, Bool.and_eq_true] at allowed ⊢
    refine ⟨?_, ih _ allowed.2⟩
    cases h : m.perm a with
    | none => simp [h, noneDenied] at allowed
    | some p => rfl

theorem mapped_of_read (m : Memory) (a : Addr) (n : Nat)
    (allowed : m.canRead a n = true) : m.allPerm (·.isSome) a n = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at allowed
  exact allPerm_mapped m a n (·.r) rfl allowed.1

theorem mapped_of_exec (m : Memory) (a : Addr) (n : Nat)
    (allowed : m.canExec a n = true) : m.allPerm (·.isSome) a n = true :=
  allPerm_mapped m a n (·.x) rfl allowed

private theorem addressOfNat_add (a : Addr) (i : Nat) :
    BitVec.ofNat 64 (a.toNat + i) = a + BitVec.ofNat 64 i := by
  simp [BitVec.ofNat_add]

theorem writeByteList_store_one (m : Memory) (a : Addr) (v : BitVec 8) :
    writeByteList m (storeBytes (n := 1) a v) = m.write8 a v := by
  simp [writeByteList, storeBytes, List.ofFn_succ]

theorem writeByteList_store_four (m : Memory) (a : Addr) (v : BitVec 32) :
    writeByteList m (storeBytes (n := 4) a v) = m.write32 a v := by
  simp [writeByteList, storeBytes, List.ofFn_succ, addressOfNat_add, Arm64.Memory.write32]

theorem writeByteList_store_eight (m : Memory) (a : Addr) (v : BitVec 64) :
    writeByteList m (storeBytes (n := 8) a v) = m.write64 a v := by
  simp [writeByteList, storeBytes, List.ofFn_succ, addressOfNat_add, Arm64.Memory.write64]


/-- Control registers for identity translation in a machine-mode call. -/
structure BareMachine (s : RAMState) : Prop where
  privilege : s.regs.get? Register.cur_privilege = some .Machine
  status : ∃ status : BitVec 64, s.regs.get? Register.mstatus = some status ∧
    _get_Mstatus_MPRV status = 0

/-- Attributes of an ordinary physical RAM access on this Sail machine.
    These are the upstream checks that precede any byte-memory operation. -/
structure PhysicalRAM (s : RAMState) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop where
  inRange : a.toNat + n ≤ 2 ^ 64
  attributes : (pmaCheck (.Physaddr a) n access .PBMT_PMA false).run s =
    .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s
  protection : (pmpCheck (.Physaddr a) n access .Machine).run s = .ok none s

theorem physicalRAM_pma (s : RAMState) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (ram : PhysicalRAM s a n access) :
    (check_pma_with_pmp_priority access .PBMT_PMA .Machine (.Physaddr a) n false).run s =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s := by
  have attrs := ram.attributes
  simp only [EStateM.run] at attrs
  simp [check_pma_with_pmp_priority, EStateM.run, bind, EStateM.bind, pure,
    EStateM.pure, attrs]

theorem translateAddr_bare (s : RAMState) (a : Addr)
    (access : MemoryAccessType mem_payload)
    (scalar : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ())
    (bare : BareMachine s) :
    (translateAddr (.Virtaddr a) access).run s = .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have plain : is_shadow_stack_access access s = .ok false s := by
    rcases scalar with rfl | rfl | rfl <;> rfl
  have privilege : effectivePrivilege access status .Machine s = .ok .Machine s := by
    unfold effectivePrivilege
    simp only [hMprv, show ((0 : BitVec 1) == 1#1) = false from rfl, Bool.and_false, Bool.false_eq_true, ite_false]
    rfl
  simp [translateAddr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, hStatus, hPriv, privilege, translationMode,
      plain, bits_of_virtaddr, init_ext_ptw,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl, zero_extend, Sail.BitVec.zeroExtend]

private theorem addInt_zero (a : Addr) : Sail.BitVec.addInt a 0 = a := by
  change a + (0 : Addr) = a
  exact BitVec.add_zero a

theorem checked_mem_read_RAM (m : Memory) (s : RAMState) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (positive : 0 < n)
    (ram : PhysicalRAM s a n access)
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees m s) (mapped : m.allPerm (·.isSome) a n = true) :
    (checked_mem_read access .PBMT_PMA .Machine (.Physaddr a) n false false false false).run s =
      .ok (.Ok (readValue m a n, ())) s := by
  have pma := physicalRAM_pma s a n access ram
  have pmp := ram.protection
  have rd := read_ram_plain m s a n agree ram.inRange mapped
  simp only [EStateM.run] at pma pmp ordinary rd
  simp [checked_mem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, ordinary, rd, Functions.split_misaligned,
    Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
    read_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.assert, addInt_zero,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
    default_meta]
  have fullWidth : (8 * (n : Int)).toNat = 8 * n := by omega
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', fullWidth, zeros,
    BitVec.zeroExtend]
  have sliceWidth : (8 * (n : Int) - 1).toNat - (0 * (n : Int)).toNat + 1 = 8 * n :=
    by omega
  rw [sliceWidth]
  simp

theorem mem_read_RAM (m : Memory) (s : RAMState) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (positive : 0 < n)
    (bare : BareMachine s) (ram : PhysicalRAM s a n access)
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees m s) (mapped : m.allPerm (·.isSome) a n = true) :
    (mem_read access .PBMT_PMA (.Physaddr a) n false false false).run s =
      .ok (.Ok (readValue m a n)) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have read := checked_mem_read_RAM m s a n access positive ram ordinary agree mapped
  simp only [EStateM.run] at read
  simp [mem_read, mem_read_priv, mem_read_priv_meta, MemoryOpResult_drop_meta,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    hStatus, hMprv, hPriv, read]

private theorem extractForStore (n : Nat) (v : BitVec (8 * n)) (hn : 0 < n) :
    (Sail.BitVec.extractLsb v (8 * (n : Int) - 1).toNat (0 * (n : Int)).toNat).setWidth (8 * n) =
      v := by
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  have sliceWidth : (8 * (n : Int) - 1).toNat - (0 * (n : Int)).toNat + 1 = 8 * n :=
    by omega
  rw [sliceWidth]
  simp

theorem checked_mem_write_RAM (s : RAMState) (a : Addr) (n : Nat) (v : BitVec (8 * n))
    (positive : 0 < n) (ram : PhysicalRAM s a n (.Store .Data))
    (ordinary : (within_mmio_writable (.Physaddr a) n).run s = .ok false s) :
    (checked_mem_write (.Physaddr a) n v (.Store .Data) .PBMT_PMA .Machine () false false false).run s =
      .ok (.Ok true) (putByteList s (storeBytes a v)) := by
  have pma := physicalRAM_pma s a n (.Store .Data) ram
  have pmp := ram.protection
  have wr := write_ram_plain s a n v
  simp only [EStateM.run] at pma pmp ordinary wr
  simp [checked_mem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, ordinary, Functions.split_misaligned,
    Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
    write_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.assert, addInt_zero,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
    extractForStore n v positive, wr]

theorem mem_write_value_RAM (s : RAMState) (a : Addr) (n : Nat) (v : BitVec (8 * n))
    (positive : 0 < n) (bare : BareMachine s) (ram : PhysicalRAM s a n (.Store .Data))
    (ordinary : (within_mmio_writable (.Physaddr a) n).run s = .ok false s) :
    (mem_write_value (.Physaddr a) n v (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (putByteList s (storeBytes a v)) := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have write := checked_mem_write_RAM s a n v positive ram ordinary
  simp only [EStateM.run] at write
  simp [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, default_meta,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    hStatus, hMprv, hPriv, write]

theorem mem_write_ea_RAM (s : RAMState) (a : Addr) (n : Nat) (bare : BareMachine s)
    (ram : PhysicalRAM s a n (.Store .Data)) :
    (mem_write_ea (.Physaddr a) n (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok ()) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have pma := physicalRAM_pma s a n (.Store .Data) ram
  have pmp := ram.protection
  simp only [EStateM.run] at pma pmp
  simp [mem_write_ea, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, Functions.split_misaligned, Functions.bits_of_physaddr,
    Functions.misaligned_order, sys_misaligned_order_decreasing, write_kind_of_flags,
    untilFuelM, untilFuelM.go, PreSail.assert, addInt_zero,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl, write_ram_ea,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, hStatus, hMprv, hPriv]


inductive Width where
  | byte | word | double
  deriving BEq

def Width.bytes : Width → Nat
  | .byte => 1
  | .word => 4
  | .double => 8

def Width.load (w : Width) (m : Memory) (a : Addr) : Addr :=
  match w with
  | .byte => (m.read8 a).zeroExtend 64
  | .word => (m.read32 a).signExtend 64
  | .double => m.read64 a

def Width.store (w : Width) (m : Memory) (a : Addr) (v : Addr) : Memory :=
  match w with
  | .byte => m.write8 a (v.setWidth 8)
  | .word => m.write32 a (v.setWidth 32)
  | .double => m.write64 a v

/-- These conditions let Sail take the unsplit path through a data access.
    Pointer masking and access geometry are checked separately from RAM. -/
structure ScalarDataRAM (s : RAMState) (a : Addr) (n : Nat) : Prop where
  noPointerMask : s.regs.get? Register.mseccfg = some 0
  aligned : is_aligned_vaddr (.Virtaddr a) n = true
  singlePage : (split_on_page_boundary a n).run s = .ok (↑n, 0) s

private theorem bare_translation_mode :
    (Privilege.Machine == .Machine) = true := rfl

private theorem same_bare : (SATPMode.Bare != .Bare) = false := rfl
private theorem eq_bare : (SATPMode.Bare == .Bare) = true := rfl

/-- Expands the state and error monads in the generated Sail terms. -/
local macro "simpState" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [$args,*, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, effectivePrivilege, translationMode, Functions.not, bare_translation_mode, same_bare, eq_bare])

theorem transformDataAddress_bare (s : RAMState) (a : Addr)
    (access : MemoryAccessType mem_payload)
    (scalar : access = .Load .Data ∨ access = .Store .Data)
    (bare : BareMachine s) (mask : s.regs.get? Register.mseccfg = some 0) :
    (transform_effective_address (.Virtaddr a) access).run s = .ok (.Virtaddr a) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have loadGuard0 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have loadGuard1 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have loadGuard2 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  have storeGuard0 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have storeGuard1 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have storeGuard2 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  rcases scalar with rfl | rfl <;>
    simpState [transform_effective_address, hStatus, hMprv, hPriv, get_pmlen,
      is_pmm_applicable, get_pmm, mask, _get_Seccfg_PMM, pmm_mode_backwards,
      pm_transform_PA, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
      zero_extend, Sail.BitVec.zeroExtend,
      loadGuard0, loadGuard1, loadGuard2, storeGuard0, storeGuard1, storeGuard2]

private theorem translate_and_read_RAM (m : Memory) (s : RAMState) (a : Addr) (n : Nat)
    (positive : 0 < n) (bare : BareMachine s) (ram : PhysicalRAM s a n (.Load .Data))
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees m s) (allowed : m.canRead a n = true) :
    (translate_and_read_value (.Virtaddr a) n (.Load .Data) false false false).run s =
      .ok (.Ok (.Physaddr a, readValue m a n)) s := by
  have addr := translateAddr_bare s a (.Load .Data) (Or.inl rfl) bare
  have read := mem_read_RAM m s a n (.Load .Data) positive bare ram ordinary agree
    (mapped_of_read m a n allowed)
  simp only [EStateM.run] at addr read
  simp [translate_and_read_value, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    addr, read]

private theorem fullWidth (n : Nat) (positive : 0 < n) :
    (8 * (n : Int) - 1).toNat - 0 + 1 = 8 * n := by omega

theorem vmem_read_addr_RAM (m : Memory) (s : RAMState) (a : Addr) (n : Nat)
    (positive : 0 < n) (bare : BareMachine s) (dataRAM : ScalarDataRAM s a n)
    (ram : PhysicalRAM s a n (.Load .Data))
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees m s) (allowed : m.canRead a n = true) :
    (vmem_read_addr (.Virtaddr a) n (.Load .Data) false false false).run s =
      .ok (.Ok (readValue m a n)) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have page := dataRAM.singlePage
  have alignment := dataRAM.aligned
  have read := translate_and_read_RAM m s a n positive bare ram ordinary agree allowed
  simp only [EStateM.run] at page read
  simpState [vmem_read_addr, hStatus, hMprv, hPriv, page, alignment, read,
    sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]
  rw [show (8 * (n : Int) - 1).toNat + 1 = 8 * n by omega]
  simp

private theorem storeSlice (n : Nat) (v : BitVec (8 * n)) (positive : 0 < n) :
    (Sail.BitVec.extractLsb v (8 * (n : Int) - 1).toNat 0).setWidth (8 * n) = v := by
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]
  rw [fullWidth n positive]
  simp

theorem vmem_write_addr_RAM (s : RAMState) (a : Addr) (n : Nat) (v : BitVec (8 * n))
    (positive : 0 < n) (bare : BareMachine s) (dataRAM : ScalarDataRAM s a n)
    (ram : PhysicalRAM s a n (.Store .Data))
    (ordinary : (within_mmio_writable (.Physaddr a) n).run s = .ok false s) :
    (vmem_write_addr (.Virtaddr a) n v (.Store .Data) false false false).run s =
      .ok (.Ok true) (putByteList s (storeBytes a v)) := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have page := dataRAM.singlePage
  have alignment := dataRAM.aligned
  have addr := translateAddr_bare s a (.Store .Data) (Or.inr (Or.inl rfl)) bare
  have ea := mem_write_ea_RAM s a n bare ram
  have write := mem_write_value_RAM s a n v positive bare ram ordinary
  simp only [EStateM.run] at page addr ea write
  have storeOrdinary : is_store_conditional (.Store .Data : MemoryAccessType mem_payload) = false := rfl
  simpState [vmem_write_addr, hStatus, hMprv, hPriv, page, alignment, addr, ea, write,
    sys_misaligned_order_decreasing, bits_of_virtaddr, storeOrdinary,
    PreSail.assert, storeSlice n v positive]

private theorem transformedGprAddress (m : RAMState) (s : CPU) (base : Reg)
    (offset : Addr) (n : Nat) (access : MemoryAccessType mem_payload)
    (scalar : access = .Load .Data ∨ access = .Store .Data)
    (bare : BareMachine m) (mask : m.regs.get? Register.mseccfg = some 0)
    (regs : RegistersAgree m s) :
    (get_transformed_data_addr (.Regidx base) offset access n).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr (s.reg base + offset))) m := by
  have read := run_readGpr m s regs base
  have addr := transformDataAddress_bare m (s.reg base + offset) access scalar bare mask
  simp only [EStateM.run] at read addr
  simp [get_transformed_data_addr, ext_data_get_addr, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, read, addr]

private theorem width_positive (w : Width) : 0 < w.bytes := by cases w <;> decide

private theorem extend_readValue (m : Memory) (a : Addr) (w : Width) :
    extend_value (w == .byte) (readValue m a w.bytes) = w.load m a := by
  cases w <;> simp [Width.load, Width.bytes, extend_value, readValue_one, readValue_four,
    readValue_eight, zero_extend, sign_extend, Sail.BitVec.zeroExtend, Sail.BitVec.signExtend,
    show (Width.byte == Width.byte) = true from rfl,
    show (Width.word == Width.byte) = false from rfl,
    show (Width.double == Width.byte) = false from rfl]

private theorem execute_LOAD_RAM_extend (m : RAMState) (s : CPU) (memory : Memory) (base dst : Reg) (imm : BitVec 12)
    (w : Width) (unsigned : Bool) (bare : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees memory m) :
    let a := s.reg base + imm.signExtend 64
    ScalarDataRAM m a w.bytes → PhysicalRAM m a w.bytes (.Load .Data) →
    (within_mmio_readable (.Physaddr a) w.bytes).run m = .ok false m →
    memory.canRead a w.bytes = true →
    (execute_LOAD imm (.Regidx base) (.Regidx dst) unsigned w.bytes).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (extend_value unsigned (readValue memory a w.bytes))) := by
  intro a dataRAM ram ordinary allowed
  have adr := transformedGprAddress m s base (imm.signExtend 64) w.bytes (.Load .Data)
    (Or.inl rfl) bare dataRAM.noPointerMask regs
  have val := vmem_read_addr_RAM memory m a w.bytes (width_positive w)
    bare dataRAM ram ordinary agree allowed
  have read :
      (vmem_read (.Regidx base) (imm.signExtend 64) w.bytes (.Load .Data) false false false).run m =
        .ok (.Ok (readValue memory a w.bytes)) m := by
    simp only [EStateM.run, a] at adr val
    simpState [vmem_read, adr, val]
    rfl
  have wr := run_writeGpr m dst (extend_value unsigned (readValue memory a w.bytes))
  simp only [EStateM.run] at read wr
  have widthCheck : w.bytes ≤ Functions.xlen_bytes := by cases w <;> decide
  simp [execute_LOAD, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.assert, widthCheck, sign_extend, Sail.BitVec.signExtend, read, wr,
    RETIRE_SUCCESS]

theorem execute_LOAD_RAM (m : RAMState) (s : CPU) (memory : Memory) (base dst : Reg) (imm : BitVec 12)
    (w : Width) (bare : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees memory m) :
    let a := s.reg base + imm.signExtend 64
    ScalarDataRAM m a w.bytes → PhysicalRAM m a w.bytes (.Load .Data) →
    (within_mmio_readable (.Physaddr a) w.bytes).run m = .ok false m →
    memory.canRead a w.bytes = true →
    (execute_LOAD imm (.Regidx base) (.Regidx dst) (w == .byte) w.bytes).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (w.load memory a)) := by
  simpa only [extend_readValue] using
    execute_LOAD_RAM_extend m s memory base dst imm w (w == .byte) bare regs agree

/-- The RV64 LWU instruction zero-extends the loaded 32-bit word. -/
theorem execute_LWU_RAM (m : RAMState) (s : CPU) (memory : Memory) (base dst : Reg) (imm : BitVec 12)
    (bare : BareMachine m) (regs : RegistersAgree m s) (agree : RAMAgrees memory m) :
    let a := s.reg base + imm.signExtend 64
    ScalarDataRAM m a 4 → PhysicalRAM m a 4 (.Load .Data) →
    (within_mmio_readable (.Physaddr a) 4).run m = .ok false m →
    memory.canRead a 4 = true →
    (execute_LOAD imm (.Regidx base) (.Regidx dst) true 4).run m =
      .ok (.Retire_Success ()) (writeGpr m dst ((memory.read32 a).zeroExtend 64)) := by
  simpa [Width.bytes, readValue_four, extend_value, zero_extend, Sail.BitVec.zeroExtend] using
    execute_LOAD_RAM_extend m s memory base dst imm .word true bare regs agree

private theorem writeByteList_storeWidth (m : Memory) (a : Addr) (v : Addr) (w : Width) :
    writeByteList m (storeBytes (n := w.bytes) a (v.setWidth (8 * w.bytes))) = w.store m a v := by
  cases w <;> simp [Width.store, Width.bytes, writeByteList_store_one,
    writeByteList_store_four, writeByteList_store_eight]

private theorem extractWord (v : Addr) (w : Width) :
    (Sail.BitVec.extractLsb v (((w.bytes : Int) * 8) - 1).toNat 0).setWidth (8 * w.bytes) =
      v.setWidth (8 * w.bytes) := by
  cases w <;> simp [Width.bytes, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.setWidth_eq_extractLsb']

theorem execute_STORE_RAM_exact (m : RAMState) (s : CPU) (base src : Reg) (imm : BitVec 12)
    (w : Width) (bare : BareMachine m) (regs : RegistersAgree m s) :
    let a := s.reg base + imm.signExtend 64
    ScalarDataRAM m a w.bytes → PhysicalRAM m a w.bytes (.Store .Data) →
    (within_mmio_writable (.Physaddr a) w.bytes).run m = .ok false m →
    (execute_STORE imm (.Regidx src) (.Regidx base) w.bytes).run m =
      .ok (.Retire_Success ())
        (putByteList m (storeBytes a ((s.reg src).setWidth (8 * w.bytes)))) := by
  intro a dataRAM ram ordinary
  let v := (s.reg src).setWidth (8 * w.bytes)
  have adr := transformedGprAddress m s base (imm.signExtend 64) w.bytes (.Store .Data)
    (Or.inr rfl) bare dataRAM.noPointerMask regs
  have val := vmem_write_addr_RAM m a w.bytes v (width_positive w)
    bare dataRAM ram ordinary
  have write :
      (vmem_write (.Regidx base) (imm.signExtend 64) w.bytes v (.Store .Data) false false false).run m =
        .ok (.Ok true) (putByteList m (storeBytes a v)) := by
    simp only [EStateM.run, a] at adr val
    simpState [vmem_write, adr, val]
    rfl
  have rd := run_readGpr m s regs src
  simp only [EStateM.run] at write rd
  have widthCheck : w.bytes ≤ Functions.xlen_bytes := by cases w <;> decide
  simp [execute_STORE, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.assert, widthCheck, sign_extend, Sail.BitVec.signExtend, rd, write,
    extractWord (s.reg src) w, v, RETIRE_SUCCESS]

theorem execute_STORE_RAM (m : RAMState) (s : CPU) (memory : Memory) (base src : Reg) (imm : BitVec 12)
    (w : Width) (bare : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees memory m) :
    let a := s.reg base + imm.signExtend 64
    ScalarDataRAM m a w.bytes → PhysicalRAM m a w.bytes (.Store .Data) →
    (within_mmio_writable (.Physaddr a) w.bytes).run m = .ok false m →
    ∃ m', (execute_STORE imm (.Regidx src) (.Regidx base) w.bytes).run m =
      .ok (.Retire_Success ()) m' ∧ m'.regs = m.regs ∧ RAMAgrees (w.store memory a (s.reg src)) m' := by
  intro a dataRAM ram ordinary
  let v := (s.reg src).setWidth (8 * w.bytes)
  refine ⟨putByteList m (storeBytes a v),
    execute_STORE_RAM_exact m s base src imm w bare regs dataRAM ram ordinary,
    putByteList_regs _ _, ?_⟩
  rw [← writeByteList_storeWidth]
  exact storeBytes_agrees memory m a w.bytes v agree ram.inRange

/-- The physical byte map changes only at the addresses named by a store. -/
theorem putByteList_lookup_outside (s : RegisterMachine) (bytes : List (Nat × BitVec 8))
    (address : Nat) (outside : ∀ pair ∈ bytes, address ≠ pair.1) :
    (putByteList s bytes).mem.get? address = s.mem.get? address := by
  induction bytes generalizing s with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨base, value⟩ := first
    have apart : address ≠ base := outside (base, value) List.mem_cons_self
    change (putByteList (putByte s base value) rest).mem.get? address = s.mem.get? address
    rw [ih _ (fun pair member => outside pair (List.mem_cons_of_mem _ member))]
    simp [putByte, Std.ExtHashMap.getElem?_insert, apart, Ne.symm apart]

private theorem putByteList_preserves_agreement (bytes : List (Nat × BitVec 8))
    (a b : RegisterMachine) (addr : Nat) (same : a.mem.get? addr = b.mem.get? addr) :
    (putByteList a bytes).mem.get? addr = (putByteList b bytes).mem.get? addr := by
  induction bytes generalizing a b with
  | nil => exact same
  | cons first rest ih =>
    obtain ⟨base, byte⟩ := first
    change (putByteList {a with mem := a.mem.insert base byte} rest).mem.get? addr =
      (putByteList {b with mem := b.mem.insert base byte} rest).mem.get? addr
    apply ih
    by_cases written : addr = base
    · subst addr
      simp
    · simpa [Std.ExtHashMap.getElem?_insert, written, Ne.symm written] using same

theorem putByteList_agrees_at_store (bytes : List (Nat × BitVec 8))
    (a b : RegisterMachine) (addr : Nat) (written : ∃ byte, (addr, byte) ∈ bytes) :
    (putByteList a bytes).mem.get? addr = (putByteList b bytes).mem.get? addr := by
  induction bytes generalizing a b with
  | nil => simp at written
  | cons first rest ih =>
    obtain ⟨base, byte⟩ := first
    obtain ⟨value, member⟩ := written
    change (putByteList {a with mem := a.mem.insert base byte} rest).mem.get? addr =
      (putByteList {b with mem := b.mem.insert base byte} rest).mem.get? addr
    rcases List.mem_cons.mp member with equal | tail
    · have pos := congrArg Prod.fst equal
      dsimp at pos
      subst addr
      apply putByteList_preserves_agreement
      simp
    · exact ih _ _ ⟨value, tail⟩

end SnappyProofs.RISCV64Scalar
