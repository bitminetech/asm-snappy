import SnappyProofs.CompressBlock.RISCV64Transfers

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree)
open SnappyProofs.ARM64Memory

private theorem writeLanes_permissions {before current : Memory}
    (rights : PermissionsAgree before current) (lanes : List (Nat × BitVec 8)) :
    PermissionsAgree before (writeByteList current lanes) := by
  induction lanes generalizing current with
  | nil => exact rights
  | cons lane rest ih =>
    obtain ⟨addr, value⟩ := lane
    let dest := BitVec.ofNat 64 addr
    change PermissionsAgree before (writeByteList (current.write8 dest value) rest)
    apply ih
    have perm := allPerm_eq (fun a => write8_perm current dest a value)
    refine ⟨fun a n readable => write8_preserves_readability _ _ _ _ _ (rights.1 a n readable), ?_, ?_⟩
    · intro a n
      exact (perm _ _ _).trans (rights.2.1 a n)
    · intro a n
      exact (perm _ _ _).trans (rights.2.2 a n)

private theorem writeLanes_keepsCells (memory : Memory) (lanes : List (Nat × BitVec 8))
    (addr : Addr) (other : ∀ lane ∈ lanes, addr ≠ BitVec.ofNat 64 lane.1) :
    (writeByteList memory lanes).cells addr = memory.cells addr := by
  induction lanes generalizing memory with
  | nil => rfl
  | cons lane rest ih =>
    obtain ⟨dest, value⟩ := lane
    change (writeByteList (memory.write8 (BitVec.ofNat 64 dest) value) rest).cells addr = _
    rw [ih _ (fun lane present => other lane (List.mem_cons_of_mem _ present))]
    have apart := other (dest, value) List.mem_cons_self
    simp [Arm64.Memory.write8, apart]

theorem storeBytes_owned {start : Call} (entry : Entry image start) {address : Addr}
    {width : Nat} {value : BitVec (8 * width)} (owns : Writable start address width)
    {lane : Nat × BitVec 8} (member : lane ∈ storeBytes address value) :
    (BitVec.ofNat 64 lane.1).toNat = lane.1 ∧ Writable start (BitVec.ofNat 64 lane.1) 1 := by
  rw [storeBytes, List.mem_ofFn] at member
  obtain ⟨i, rfl⟩ := member
  obtain ⟨addressNat, writable⟩ := byteOfWrite entry owns i.isLt
  have equality : BitVec.ofNat 64 (address.toNat + i.val) = address + BitVec.ofNat 64 i.val := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (BitVec.ofNat 64 (address.toNat + i.val)).toNat = address.toNat + i.val ∧
    Writable start (BitVec.ofNat 64 (address.toNat + i.val)) 1
  rw [equality]
  exact ⟨addressNat, writable⟩

theorem Cursor.store_step {start : Call} (c : Cursor start) (entry : Entry image start)
    {site : Site} (located : siteAt site.offset = some site)
    (pc : c.cpu.pc = start.code + BitVec.ofNat 64 site.offset)
    {address : Addr} {width : Nat} {value : BitVec (8 * width)}
    (owns : Writable start address width) (range : address.toNat + width ≤ 2 ^ 64)
    (action : let seed := setNextPC c.machine (c.cpu.advance site.encoding.bytes.length).pc
      (executeSupported site.instruction).run seed = .ok (.Retire_Success ())
        (putByteList seed (storeBytes address value)))
    (scope : DataScoped start c.cpu site) :
    ∃ after : Cursor start, Retirement image start.code (observed c.cpu site) c.machine after.machine ∧
      after.cpu = c.cpu.advance site.encoding.bytes.length ∧
      after.memory = writeByteList c.memory (storeBytes address value) := by
  let next := (c.cpu.advance site.encoding.bytes.length).pc
  let seed := setNextPC c.machine next
  let lanes := storeBytes address value
  let stored := putByteList seed lanes
  let final := setPC stored next
  have regs : stored.regs = seed.regs := putByteList_regs _ _
  have nextPC : stored.regs.get? .nextPC = some next := by rw [regs]; exact lookup_setNextPC _ _
  have run := run_retireScalar c.machine stored c.cpu c.registers _ site.instruction next action nextPC
  have projected : RegistersAgree stored c.cpu := by
    have prior := c.registers.next next
    exact ⟨by rw [regs]; exact prior.pc, fun r => by simpa only [readGpr, regs] using prior.gprs r⟩
  have stable : SystemRegistersAgree seed stored := fun r _ => by rw [regs]
  have keep : SystemRegistersAgree c.machine final :=
    (SystemRegistersAgree.setNextPC _ _).trans (stable.trans (SystemRegistersAgree.setPC _ _))
  have ram : RAMAgrees (writeByteList c.memory lanes) final :=
    storeBytes_agrees c.memory seed address width value c.ram range
  have cells (a : Addr) (outside : ¬Writable start a 1) :
      (writeByteList c.memory lanes).cells a = start.memory.cells a := by
    refine (writeLanes_keepsCells _ _ _ ?_).trans (c.cells a outside)
    intro lane member equal
    exact outside (equal.symm ▸ (storeBytes_owned entry owns member).2)
  have raw (a : Addr) (outside : ¬Writable start a 1) :
      final.mem.get? a.toNat = start.machine.mem.get? a.toNat := by
    change stored.mem.get? a.toNat = _
    refine (putByteList_lookup_outside seed lanes a.toNat ?_).trans (c.raw a outside)
    intro lane member equal
    obtain ⟨nat, writable⟩ := storeBytes_owned entry owns member
    have same : BitVec.ofNat 64 lane.1 = a := BitVec.eq_of_toNat_eq (nat.trans equal.symm)
    exact outside (same ▸ writable)
  have retired := c.retire entry located pc run
  have history := c.history.extend retired (c.observedScope entry located pc scope)
  let after : Cursor start :=
    ⟨final, c.cpu.advance site.encoding.bytes.length, writeByteList c.memory lanes,
      projected.setPC next, ram, c.system.trans keep, writeLanes_permissions c.permissions lanes, cells, raw, history⟩
  exact ⟨after, retired, rfl, rfl⟩

theorem Cursor.store8 {start : Call} (c : Cursor start) (entry : Entry image start) {site : Site}
    (located : siteAt site.offset = some site) (pc : c.cpu.pc = start.code + BitVec.ofNat 64 site.offset)
    (base src : Reg) (imm : BitVec 12)
    (encoding : site.encoding.bytes.length = 4 ∧ site.instruction = .STORE (imm, .Regidx src, .Regidx base, 1))
    (owns : Writable start (c.cpu.reg base + imm.signExtend 64) 1) :
    ∃ after : Cursor start, Retirement image start.code (observed c.cpu site) c.machine after.machine ∧
      after.cpu = c.cpu.advance 4 ∧
      after.memory = c.memory.write8 (c.cpu.reg base + imm.signExtend 64) ((c.cpu.reg src).setWidth 8) := by
  let dest := c.cpu.reg base + imm.signExtend 64
  let value := (c.cpu.reg src).setWidth 8
  let seed := setNextPC c.machine (c.cpu.advance 4).pc
  have stable := c.system.trans (SystemRegistersAgree.setNextPC c.machine (c.cpu.advance 4).pc)
  have grant := entry.grants.write seed c.memory dest 1 stable c.permissions owns (.inl rfl)
  have action : let seed := setNextPC c.machine (c.cpu.advance site.encoding.bytes.length).pc
      (executeSupported site.instruction).run seed =
        .ok (.Retire_Success ()) (putByteList seed (storeBytes (n := 1) dest value)) := by
    rw [encoding.1, encoding.2]
    exact execute_STORE_RAM_exact seed c.cpu base src imm .byte grant.bare
      (c.registers.next (c.cpu.advance 4).pc) grant.data grant.physical grant.ordinary
  obtain ⟨after, ran, cpu, memory⟩ := c.store_step entry located pc owns grant.physical.inRange action
    (scopeDataWrite (by rw [encoding.2]; rfl) owns)
  refine ⟨after, ran, by rwa [encoding.1] at cpu, ?_⟩
  rwa [writeByteList_store_one] at memory

theorem Cursor.store64 {start : Call} (c : Cursor start) (entry : Entry image start) {site : Site}
    (located : siteAt site.offset = some site) (pc : c.cpu.pc = start.code + BitVec.ofNat 64 site.offset)
    (base src : Reg) (imm : BitVec 12)
    (encoding : site.encoding.bytes.length = 4 ∧ site.instruction = .STORE (imm, .Regidx src, .Regidx base, 8))
    (owns : Writable start (c.cpu.reg base + imm.signExtend 64) 8)
    (align : (c.cpu.reg base + imm.signExtend 64).toNat % 8 = 0) :
    ∃ after : Cursor start, Retirement image start.code (observed c.cpu site) c.machine after.machine ∧
      after.cpu = c.cpu.advance 4 ∧
      after.memory = c.memory.write64 (c.cpu.reg base + imm.signExtend 64) (c.cpu.reg src) := by
  let dest := c.cpu.reg base + imm.signExtend 64
  let value := c.cpu.reg src
  let seed := setNextPC c.machine (c.cpu.advance 4).pc
  have stable := c.system.trans (SystemRegistersAgree.setNextPC c.machine (c.cpu.advance 4).pc)
  have grant := entry.grants.write seed c.memory dest 8 stable c.permissions owns (.inr ⟨.inr (.inr rfl), align⟩)
  have action : let seed := setNextPC c.machine (c.cpu.advance site.encoding.bytes.length).pc
      (executeSupported site.instruction).run seed =
        .ok (.Retire_Success ()) (putByteList seed (storeBytes (n := 8) dest value)) := by
    rw [encoding.1, encoding.2]
    exact execute_STORE_RAM_exact seed c.cpu base src imm .double grant.bare
      (c.registers.next (c.cpu.advance 4).pc) grant.data grant.physical grant.ordinary
  obtain ⟨after, ran, cpu, memory⟩ := c.store_step entry located pc owns grant.physical.inRange action
    (scopeDataWrite (by rw [encoding.2]; rfl) owns)
  refine ⟨after, ran, by rwa [encoding.1] at cpu, ?_⟩
  rwa [writeByteList_store_eight] at memory

theorem Cursor.store16 {start : Call} (c : Cursor start) (entry : Entry image start) {site : Site}
    (located : siteAt site.offset = some site) (pc : c.cpu.pc = start.code + BitVec.ofNat 64 site.offset)
    (base src : Reg) (imm : BitVec 12)
    (encoding : site.encoding.bytes.length = 4 ∧ site.instruction = .STORE (imm, .Regidx src, .Regidx base, 2))
    (owns : Writable start (c.cpu.reg base + imm.signExtend 64) 2)
    (align : (c.cpu.reg base + imm.signExtend 64).toNat % 2 = 0) :
    ∃ after : Cursor start, Retirement image start.code (observed c.cpu site) c.machine after.machine ∧
      after.cpu = c.cpu.advance 4 ∧
      after.memory = writeByteList c.memory
        (storeBytes (n := 2) (c.cpu.reg base + imm.signExtend 64) ((c.cpu.reg src).setWidth 16)) := by
  let dest := c.cpu.reg base + imm.signExtend 64
  let value := (c.cpu.reg src).setWidth 16
  let seed := setNextPC c.machine (c.cpu.advance 4).pc
  have stable := c.system.trans (SystemRegistersAgree.setNextPC c.machine (c.cpu.advance 4).pc)
  have grant := entry.grants.write seed c.memory dest 2 stable c.permissions owns (.inr ⟨.inl rfl, align⟩)
  have action : let seed := setNextPC c.machine (c.cpu.advance site.encoding.bytes.length).pc
      (executeSupported site.instruction).run seed =
        .ok (.Retire_Success ()) (putByteList seed (storeBytes (n := 2) dest value)) := by
    rw [encoding.1, encoding.2]
    exact execute_SH seed c.cpu base src imm grant.bare
      (c.registers.next (c.cpu.advance 4).pc) grant.data grant.physical grant.ordinary
  obtain ⟨after, ran, cpu, memory⟩ := c.store_step entry located pc owns grant.physical.inRange action
    (scopeDataWrite (by rw [encoding.2]; rfl) owns)
  refine ⟨after, ran, by rwa [encoding.1] at cpu, ?_⟩
  exact memory

end Snappy.CompressBlock.RISCV64
