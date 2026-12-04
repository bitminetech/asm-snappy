import SnappyProofs.Crc32c.RISCV64Policy
import SnappyProofs.Crc32c.RISCV64Control
import SnappyProofs.ARM64Memory

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

def outputAddress (s : CPU) : Addr := s.reg 11

structure OutputStoreGrant (m : RegisterMachine) (s : CPU) (memory : Memory) : Prop where
  bare : BareMachine (setNextPC m (s.advance 4).pc)
  store : StoreGrant (setNextPC m (s.advance 4).pc) (outputAddress s) 8
  writable : memory.canWrite (outputAddress s) 8 = true

def storedMachine (m : RegisterMachine) (s : CPU) : RegisterMachine :=
  let pc := (s.advance 4).pc
  let seeded := setNextPC m pc
  let stored := putByteList seeded (storeBytes (n := 8) (outputAddress s) (s.reg 5))
  setPC stored pc

/-- The CRC output store retires and writes exactly the physical output word. -/
theorem retire_output_store (m : RegisterMachine) (s : CPU) (memory : Memory)
    (view : RegistersAgree m s) (ram : RAMAgrees memory m) (grant : OutputStoreGrant m s memory) :
    let after := storedMachine m s
    (retireScalar 4 (.STORE (0, .Regidx 5, .Regidx 11, 8))).run m = .ok true after ∧
      RegistersAgree after (s.advance 4) ∧
      RAMAgrees (memory.write64 (outputAddress s) (s.reg 5)) after ∧
      (∀ address, (∀ i < 8, address ≠ (outputAddress s).toNat + i) →
        after.mem.get? address = m.mem.get? address) ∧
      SystemRegistersAgree m after := by
  let pc := (s.advance 4).pc
  let seeded := setNextPC m pc
  let stored := putByteList seeded (storeBytes (n := 8) (outputAddress s) (s.reg 5))
  have addr : s.reg 11 + (0 : BitVec 12).signExtend 64 = outputAddress s := by
    simp [outputAddress]
  have action :
      (executeSupported (.STORE (0, .Regidx 5, .Regidx 11, 8))).run seeded =
        .ok (.Retire_Success ()) stored := by
    have writes := execute_STORE_RAM_exact seeded s 11 5 0 .double grant.bare (view.next pc)
    dsimp only at writes
    rw [addr] at writes
    exact writes grant.store.ordinary grant.store.physical grant.store.mmio
  have sameRegs : stored.regs = seeded.regs := putByteList_regs _ _
  have target : stored.regs.get? .nextPC = some pc := by
    rw [sameRegs]
    exact lookup_setNextPC m pc
  have storedView : RegistersAgree stored s := by
    have seededView := view.next pc
    refine ⟨by rw [sameRegs]; exact seededView.pc, ?_⟩
    intro r
    simpa only [readGpr, sameRegs] using seededView.gprs r
  have writeRAM : RAMAgrees (memory.write64 (outputAddress s) (s.reg 5)) stored := by
    rw [← writeByteList_store_eight memory (outputAddress s) (s.reg 5)]
    exact storeBytes_agrees memory seeded (outputAddress s) 8 (s.reg 5) ram grant.store.physical.inRange
  have system : SystemRegistersAgree seeded stored := fun r _ => by rw [sameRegs]
  refine ⟨run_retireScalar m stored s view 4 _ pc action target, storedView.setPC pc, writeRAM, ?_,
    (SystemRegistersAgree.setNextPC m pc).trans
      (system.trans (SystemRegistersAgree.setPC stored pc))⟩
  intro address outside
  change stored.mem.get? address = seeded.mem.get? address
  apply putByteList_lookup_outside
  intro pair member
  rw [storeBytes, List.mem_ofFn] at member
  obtain ⟨offset, rfl⟩ := member
  exact outside offset.val offset.isLt

def ImageByte (base address : Addr) : Prop :=
  ∃ i < 100, address = base + BitVec.ofNat 64 i

def CodeOutputDisjoint (base output : Addr) : Prop :=
  ∀ address, ImageByte base address → ∀ i < 8, address ≠ output + BitVec.ofNat 64 i

private theorem offsets : ∀ i : Fin sites.length, (slot i).offset < 97 := by
  decide +kernel

private theorem slot_bound {site : Site} (member : site ∈ sites) : site.offset < 97 := by
  obtain ⟨i, hi, exactSite⟩ := List.getElem_of_mem member
  have known := offsets ⟨i, hi⟩
  change (sites[i]'hi).offset < 97 at known
  simpa only [exactSite] using known

theorem CallCode.after_store {entry : RegisterMachine} {memory : Memory} {base output : Addr}
    (code : CallCode entry memory base) (disjoint : CodeOutputDisjoint base output) (value : Addr) :
    CallCode entry (memory.write64 output value) base := by
  let changed := memory.write64 output value
  have other (site : Site) (member : site ∈ sites) (i : Nat) (hi : i < 4) :
      ∀ j < 8, base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j := by
    apply disjoint
    refine ⟨site.offset + i, ?_, ?_⟩
    · have bound := slot_bound member
      omega
    · rw [BitVec.ofNat_add, BitVec.add_assoc]
  have low (site : Site) (member : site ∈ sites) :
      changed.read16 (base + BitVec.ofNat 64 site.offset) =
        memory.read16 (base + BitVec.ofNat 64 site.offset) :=
    SnappyProofs.ARM64Memory.write64_read16_outside memory output _ value
      (fun i hi => other site member i (by omega))
  have word (site : Site) (member : site ∈ sites) :
      changed.read32 (base + BitVec.ofNat 64 site.offset) =
        memory.read32 (base + BitVec.ofNat 64 site.offset) :=
    SnappyProofs.ARM64Memory.write64_read32_outside memory output _ value (other site member)
  refine ⟨?_, code.aligned, ?_⟩
  · intro site member
    have old := code.image site member
    unfold LoadedSite at *
    cases shape : site.encoding with
    | compressed bits =>
      rw [shape] at old
      exact (low site member).trans old
    | base bits =>
      rw [shape] at old
      exact (word site member).trans old
  · intro later same site member
    have grant := code.granted later same site member
    constructor
    · intro aligned
      have actual := grant.aligned aligned
      exact ⟨actual.physical, actual.ordinary,
        (SnappyProofs.ARM64Memory.write64_canExec memory output value _ _).trans actual.executable⟩
    · intro unaligned
      have actual := grant.lower unaligned
      exact ⟨actual.physical, actual.ordinary,
        (SnappyProofs.ARM64Memory.write64_canExec memory output value _ _).trans actual.executable⟩
    · intro unaligned wide
      have prior : isRVC (memory.read16 (base + BitVec.ofNat 64 site.offset)) = false := by
        rwa [low site member] at wide
      have actual := grant.upper unaligned prior
      exact ⟨actual.physical, actual.ordinary,
        (SnappyProofs.ARM64Memory.write64_canExec memory output value _ _).trans actual.executable⟩

theorem fetched_store {entry m : RegisterMachine} {s : CPU} {memory : Memory} {base : Addr}
    (code : CallCode entry memory base) (profile : DecodeProfile entry)
    (bare : BareMachine entry) (view : RegistersAgree m s) (same : SystemRegistersAgree entry m)
    (ram : RAMAgrees memory m) (pc : s.pc = base + 90#64)
    (grant : OutputStoreGrant m s memory) :
    let after := storedMachine m s
    FetchedRun base m [slot ⟨29, by decide⟩] after ∧
      RegistersAgree after (s.advance 4) ∧
      RAMAgrees (memory.write64 (outputAddress s) (s.reg 5)) after ∧
      after.mem = (putByteList m (storeBytes (n := 8) (outputAddress s) (s.reg 5))).mem ∧
      SystemRegistersAgree m after := by
  obtain ⟨retired, projected, written, _, preserved⟩ := retire_output_store m s memory view ram grant
  exact ⟨fetch_one code profile bare view same ram (slot ⟨29, by decide⟩) (slot_mem _) pc retired,
    projected, written, rfl, preserved⟩

end Snappy.Crc32c.RISCV64
