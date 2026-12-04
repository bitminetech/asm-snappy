import SnappyProofs.FrameCompress.RISCV64GateControl
import SnappyProofs.ReadLength.RISCV64Data

noncomputable section

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event WriteGrant StoreFrame seeded)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree)
open SnappyProofs.ARM64Memory

local macro "simpState" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [$args,*, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get])

inductive StoreWidth where
  | byte | half | double

def StoreWidth.bytes : StoreWidth → Nat
  | .byte => 1
  | .half => 2
  | .double => 8

private theorem storeExec (m : RegisterMachine) (s : CPU) (base src : Reg) (imm : BitVec 12)
    (width : StoreWidth) (bare : BareMachine m) (regs : RegistersAgree m s)
    (grant : WriteGrant memory m (s.reg base + imm.signExtend 64) width.bytes) :
    let a := s.reg base + imm.signExtend 64
    (execute_STORE imm (.Regidx src) (.Regidx base) width.bytes).run m =
      .ok (.Retire_Success ()) (putByteList m (storeBytes a ((s.reg src).setWidth (8 * width.bytes)))) := by
  intro a
  let value := (s.reg src).setWidth (8 * width.bytes)
  have baseValue := run_readGpr m s regs base
  have transformed := transformDataAddress_bare m a (.Store .Data) (.inr rfl) bare grant.data.noPointerMask
  have addr :
      (get_transformed_data_addr (.Regidx base) (imm.signExtend 64) (.Store .Data) width.bytes).run m =
        .ok (.Ext_DataAddr_OK (.Virtaddr a)) m := by
    simp only [EStateM.run, a] at baseValue transformed
    simpState [get_transformed_data_addr, ext_data_get_addr, baseValue, transformed, a]
  have widthPos : 0 < width.bytes := by cases width <;> decide
  have stored := vmem_write_addr_RAM m a width.bytes value widthPos bare grant.data grant.physical grant.ordinary
  have write :
      (vmem_write (.Regidx base) (imm.signExtend 64) width.bytes value (.Store .Data) false false false).run m =
        .ok (.Ok true) (putByteList m (storeBytes a value)) := by
    simp only [EStateM.run, a] at addr stored
    simpState [vmem_write, addr, stored]
    rfl
  have rd := run_readGpr m s regs src
  simp only [EStateM.run] at write rd
  have widthCheck : width.bytes ≤ Functions.xlen_bytes := by cases width <;> decide
  have trunc :
      (Sail.BitVec.extractLsb (s.reg src) (((width.bytes : Int) * 8) - 1).toNat 0).setWidth (8 * width.bytes) =
        value := by
    cases width <;> simp [value, StoreWidth.bytes, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.setWidth_eq_extractLsb']
  simp [execute_STORE, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, PreSail.assert, widthCheck,
    sign_extend, Sail.BitVec.signExtend, rd, write, trunc, value, RETIRE_SUCCESS]

theorem storeBytes_permission (before cur : Memory) (patch : List (Nat × BitVec 8))
    (held : PermissionsAgree before cur) : PermissionsAgree before (writeByteList cur patch) := by
  induction patch generalizing cur with
  | nil => exact held
  | cons piece later ih =>
    obtain ⟨address, value⟩ := piece
    apply ih
    refine ⟨fun a n h => write8_preserves_readability _ _ a value n (held.1 a n h), ?_, ?_⟩
    · intro a n
      unfold Arm64.Memory.canWrite
      rw [allPerm_eq (fun addr => write8_perm _ _ addr _)]
      exact held.2.1 a n
    · intro a n
      unfold Arm64.Memory.canExec
      rw [allPerm_eq (fun addr => write8_perm _ _ addr _)]
      exact held.2.2 a n

private theorem writeByteList_cells (cur : Memory) (patch : List (Nat × BitVec 8)) (address : Addr)
    (apart : ∀ piece ∈ patch, address ≠ BitVec.ofNat 64 piece.1) :
    (writeByteList cur patch).cells address = cur.cells address := by
  induction patch generalizing cur with
  | nil => rfl
  | cons piece later ih =>
    obtain ⟨atByte, value⟩ := piece
    have avoid := apart (atByte, value) List.mem_cons_self
    change (writeByteList (cur.write8 (BitVec.ofNat 64 atByte) value) later).cells address = _
    rw [ih _ (fun piece hh => apart piece (List.mem_cons_of_mem _ hh))]
    simp [Arm64.Memory.write8, avoid]

theorem Cursor.withStore {start : Invocation} (cur : Cursor start)
    {a : Addr} {n : Nat} {stored : BitVec (8 * n)} {endState : RegisterMachine} {view : CPU}
    (fits : a.toNat + n ≤ 2 ^ 64)
    (owned : ∀ i < n, Writable start.place (a + BitVec.ofNat 64 i) 1)
    (exactMem : endState.mem = (putByteList cur.machine (storeBytes a stored)).mem)
    (regs : RegistersAgree endState view) (effects : SystemRegistersAgree cur.machine endState) :
    ∃ finish : Cursor start, finish.machine = endState ∧ finish.cpu = view ∧
      finish.memory = writeByteList cur.memory (storeBytes a stored) := by
  have held := storeBytes_agrees cur.memory cur.machine a n stored cur.ram fits
  have addresses (address : Addr) (outside : ¬Writable start.place address 1)
      (piece : Nat × BitVec 8) (seen : piece ∈ storeBytes a stored) :
      address ≠ BitVec.ofNat 64 piece.1 ∧ address.toNat ≠ piece.1 := by
    obtain ⟨i, atIndex⟩ := List.mem_ofFn.mp seen
    have p := congrArg Prod.fst atIndex
    change a.toNat + i.val = piece.1 at p
    have same : BitVec.ofNat 64 piece.1 = a + BitVec.ofNat 64 i.val := by
      rw [← p, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have neq : address ≠ BitVec.ofNat 64 piece.1 := fun hit => outside ((hit.trans same).symm ▸ owned i i.isLt)
    exact ⟨neq, fun hit => neq (by rw [← hit, BitVec.ofNat_toNat, BitVec.setWidth_eq])⟩
  refine ⟨⟨endState, view, writeByteList cur.memory (storeBytes a stored), regs, ?_,
    cur.system.trans effects, storeBytes_permission _ _ _ cur.permissions, ?_, ?_⟩, rfl, rfl, rfl⟩
  · change RAMAgrees (writeByteList cur.memory (storeBytes a stored)) endState
    intro addr mapped
    rw [exactMem]
    exact held addr mapped
  · intro addr outside
    exact (writeByteList_cells _ _ _ (fun piece seen => (addresses addr outside piece seen).1)).trans
      (cur.cells addr outside)
  · intro addr outside
    rw [exactMem, putByteList_lookup_outside _ _ _ (fun piece seen => (addresses addr outside piece seen).2)]
    exact cur.raw addr outside

theorem storeRow {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    {site : Site} {offset : Nat} (width : StoreWidth) (base src : Reg) (imm : BitVec 12)
    (found : siteAt site.1 = some site) (siteOffset : site.1 = offset)
    (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (form : site.2.1.bytes.length = 4 ∧ site.2.2 = .STORE (imm, .Regidx src, .Regidx base, width.bytes))
    {address : Addr} (addr : cur.cpu.reg base + imm.signExtend 64 = address)
    (within : Writable start.place address width.bytes)
    (aligned : width.bytes = 1 ∨
      (width.bytes = 2 ∨ width.bytes = 4 ∨ width.bytes = 8) ∧ address.toNat % width.bytes = 0)
    (owned : ∀ i < width.bytes, Writable start.place (address + BitVec.ofNat 64 i) 1) :
    ∃ finish : Cursor start,
      Retires start.place.code (Snappy.ReadLength.RISCV64.site start.place.code offset 4 [⟨.write,address,width.bytes⟩])
        cur.machine finish.machine ∧ finish.cpu = cur.cpu.advance 4 ∧
      finish.memory = writeByteList cur.memory (storeBytes (n := width.bytes) address ((cur.cpu.reg src).setWidth (8 * width.bytes))) := by
  let next := (cur.cpu.advance 4).pc
  let seed := setNextPC cur.machine next
  let bytes := storeBytes (n := width.bytes) address ((cur.cpu.reg src).setWidth (8 * width.bytes))
  let physical := putByteList seed bytes
  have stores := entry.grants.write seed cur.memory address width.bytes
    (cur.system.trans (SystemRegistersAgree.setNextPC cur.machine next)) cur.permissions within aligned
  have result := storeExec seed cur.cpu base src imm width stores.bare (cur.registers.next next) (addr.symm ▸ stores)
  rw [addr] at result
  have registers : physical.regs = seed.regs := putByteList_regs _ _
  have nextPC : physical.regs.get? .nextPC = some next := by rw [registers]; exact lookup_setNextPC _ _
  have transition : (retireScalar site.2.1.bytes.length site.2.2).run cur.machine = .ok true (setPC physical next) := by
    rw [form.1, form.2]
    exact run_retireScalar _ _ _ cur.registers _ _ _ result nextPC
  have updated : RegistersAgree physical cur.cpu := by
    have sameStart := cur.registers.next next
    constructor
    · rw [registers]
      exact sameStart.pc
    · intro r
      unfold readGpr
      rw [registers]
      exact sameStart.gprs r
  have noSys : SystemRegistersAgree seed physical := fun r _ => congrArg (·.get? r) registers
  have kept := (SystemRegistersAgree.setNextPC cur.machine next).trans
    (noSys.trans (SystemRegistersAgree.setPC physical next))
  have memoryExact : (setPC physical next).mem =
      (putByteList cur.machine (storeBytes address ((cur.cpu.reg src).setWidth (8 * width.bytes)))).mem := by
    cases width <;> rfl
  obtain ⟨finish, machine, view, mem⟩ := cur.withStore (endState := setPC physical next)
    (stored := (cur.cpu.reg src).setWidth (8 * width.bytes)) stores.physical.inRange owned memoryExact (updated.setPC _) kept
  have located : cur.cpu.pc = start.place.code + BitVec.ofNat 64 site.1 := by rwa [siteOffset]
  have row := cursorRetires entry cur found located transition
  have event : wrapperObserved cur.cpu site =
      Snappy.ReadLength.RISCV64.site start.place.code offset 4 [⟨.write,address,width.bytes⟩] := by
    unfold wrapperObserved Snappy.ReadLength.RISCV64.site
    rw [pc, form.1, form.2]
    change _ ++ ([⟨.write, cur.cpu.reg base + imm.signExtend 64, width.bytes⟩] : Event) = _
    rw [addr]
  exact ⟨finish, machine.symm ▸ event ▸ row, view, mem⟩

end Snappy.FrameCompress.RISCV64
