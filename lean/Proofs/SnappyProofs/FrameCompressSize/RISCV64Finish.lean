import SnappyProofs.FrameCompressSize.RISCV64Round
import SnappyProofs.ARM64Memory

noncomputable section

namespace Snappy.FrameCompressSize.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar
open Snappy.CompressSize.RISCV64 (Encoding.bytes Site Site.offset Site.encoding Site.instruction
  DecodeProfile DecodeProfile.after LoadedSite FetchedRun FetchedRun.append FetchedRun.done FetchedRun.step)
open SnappyProofs.ARM64Memory

private def storeSite := instructionSites[10]'(by decide)

def imageStore : List Site := [storeSite]
def imageSuccess : List Site := (instructionSites.drop 11).take 2
def imageRefusal : List Site := instructionSites.drop 13

def CodeOutputDisjoint (base output : Addr) : Prop :=
  ∀ i < 40, ∀ j < 8, base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j

private theorem siteWidthBound {site : Site} (member : site ∈ instructionSites) :
    match site.encoding with
    | .compressed _ => site.offset + 2 ≤ 40
    | .base _ => site.offset + 4 ≤ 40 := by
  simp only [instructionSites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

theorem CallCode.after_store {entry : RegisterMachine} {m : Memory} {base output : Addr}
    (code : CallCode entry m base) (separate : CodeOutputDisjoint base output) (value : Addr) :
    CallCode entry (m.write64 output value) base := by
  have bytes (site : Site) (n : Nat) (bounds : site.offset + n ≤ 40) :
      ∀ i < n, ∀ j < 8, base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j := by
    intro i hi j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact separate (site.offset + i) (by omega) j hj
  have low (site : Site) (member : site ∈ instructionSites) :
      (m.write64 output value).read16 (base + BitVec.ofNat 64 site.offset) =
        m.read16 (base + BitVec.ofNat 64 site.offset) := by
    apply write64_read16_outside
    apply bytes
    have h := siteWidthBound member
    cases shape : site.encoding <;> rw [shape] at h <;> omega
  refine ⟨?_, code.aligned, ?_⟩
  · intro site member
    have loaded := code.image site member
    have width := siteWidthBound member
    unfold LoadedSite at loaded ⊢
    cases shape : site.encoding with
    | compressed word =>
      rw [shape] at loaded
      exact (low site member).trans loaded
    | base word =>
      rw [shape] at loaded width
      exact (write64_read32_outside _ _ _ _ (bytes site 4 width)).trans loaded
  · intro state same site member
    have grant := code.granted state same site member
    refine ⟨?_, ?_, ?_⟩
    · intro aligned
      have g := grant.aligned aligned
      exact ⟨g.physical, g.ordinary, (write64_canExec _ _ _ _ _).trans g.executable⟩
    · intro unaligned
      have g := grant.lower unaligned
      exact ⟨g.physical, g.ordinary, (write64_canExec _ _ _ _ _).trans g.executable⟩
    · intro unaligned wide
      rw [low site member] at wide
      have g := grant.upper unaligned wide
      exact ⟨g.physical, g.ordinary, (write64_canExec _ _ _ _ _).trans g.executable⟩

structure OutputGrant (m : RegisterMachine) (s : CPU) : Prop where
  bare : BareMachine (setNextPC m (s.advance 4).pc)
  ordinaryData : ScalarDataRAM (setNextPC m (s.advance 4).pc) (s.reg 11) 8
  physical : PhysicalRAM (setNextPC m (s.advance 4).pc) (s.reg 11) 8 (.Store .Data)
  outsideDevice : (within_mmio_writable (.Physaddr (s.reg 11)) 8).run
    (setNextPC m (s.advance 4).pc) = .ok false (setNextPC m (s.advance 4).pc)

def writeSize (m : RegisterMachine) (output size : Addr) : RegisterMachine :=
  putByteList m (storeBytes (n := 8) output size)

/-- The fetched output store writes precisely the little-endian size word. -/
theorem run_fetched_store {entry machine : RegisterMachine} {memory : Memory} {base : Addr}
    {s : CPU} (start : Stage entry machine memory s) (pc : s.pc = base + 28#64)
    (grant : OutputGrant machine s) (code : CallCode entry memory base)
    (profile : DecodeProfile entry) (bare : BareMachine entry) :
    ∃ final, FetchedRun base machine imageStore final ∧
      Stage entry final (memory.write64 (s.reg 11) (s.reg 5)) (s.advance 4) ∧
      final.mem = (writeSize machine (s.reg 11) (s.reg 5)).mem := by
  let next := (s.advance 4).pc
  let seeded := setNextPC machine next
  let stored := writeSize seeded (s.reg 11) (s.reg 5)
  let final := setPC stored next
  have addr : s.reg 11 + (0 : BitVec 12).signExtend 64 = s.reg 11 := by simp
  have action : (executeSupported (.STORE (0, .Regidx 5, .Regidx 11, 8))).run seeded =
      .ok (.Retire_Success ()) stored := by
    have raw := execute_STORE_RAM_exact seeded s 11 5 0 .double grant.bare (start.view.next next)
    dsimp only at raw
    rw [addr] at raw
    exact raw grant.ordinaryData grant.physical grant.outsideDevice
  have sameRegs : stored.regs = seeded.regs := putByteList_regs _ _
  have target : stored.regs.get? .nextPC = some next := by
    rw [sameRegs]
    exact lookup_setNextPC machine next
  have storedView : RegistersAgree stored s := by
    have seededView := start.view.next next
    refine ⟨by rw [sameRegs]; exact seededView.pc, ?_⟩
    intro r
    simpa only [readGpr, sameRegs] using seededView.gprs r
  have writeRAM : RAMAgrees (memory.write64 (s.reg 11) (s.reg 5)) stored := by
    rw [← writeByteList_store_eight memory (s.reg 11) (s.reg 5)]
    exact storeBytes_agrees memory seeded (s.reg 11) 8 (s.reg 5) start.ram grant.physical.inRange
  have sameSys : SystemRegistersAgree seeded stored := fun r _ => by rw [sameRegs]
  have retired := run_retireScalar machine stored s start.view 4 _ next action target
  have live := start.view.pc.trans (congrArg some pc)
  have fetched := fetch_step code profile bare start.same start.ram (site := storeSite)
    (List.getElem_mem (by decide)) live retired
  have sys := (SystemRegistersAgree.setNextPC machine next).trans
    (sameSys.trans (SystemRegistersAgree.setPC stored next))
  refine ⟨final, FetchedRun.step live fetched (FetchedRun.done base final),
    ⟨storedView.setPC next, start.same.trans sys, writeRAM⟩, ?_⟩
  rfl

def returnCPU (s : CPU) (ok : Bool) : CPU :=
  { s.put 10 (if ok then 0#64 else 3#64) with pc := s.reg 1 &&& ~~~(1 : Addr) }

private def statusSite (ok : Bool) : Site :=
  if ok then instructionSites[11]'(by decide) else instructionSites[13]'(by decide)
private def returnSite (ok : Bool) : Site :=
  if ok then instructionSites[12]'(by decide) else instructionSites[14]'(by decide)

/-- The selected tail retires the exact status literal and compressed RET,
without a memory access or a write to a preserved register. -/
theorem run_fetched_tail {entry machine : RegisterMachine} {memory : Memory} {base : Addr}
    {s : CPU} (ok : Bool) (start : Stage entry machine memory s)
    (pc : s.pc = base + (if ok then 32#64 else 36#64))
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry) :
    ∃ final, FetchedRun base machine (if ok then imageSuccess else imageRefusal) final ∧
      Stage entry final memory (returnCPU s ok) ∧ final.mem = machine.mem := by
  let imm : BitVec 6 := if ok then 0 else 3
  let s1 := (s.put 10 ((imm.signExtend 12).signExtend 64)).advance 2
  have statusMember : statusSite ok ∈ instructionSites := by
    cases ok <;> exact List.getElem_mem (by decide)
  have statusPC : s.pc = base + BitVec.ofNat 64 (statusSite ok).offset := by
    cases ok <;> exact pc
  have statusStep : RegisterRetires machine (statusSite ok).encoding.bytes.length
      (statusSite ok).instruction s1 := by
    cases ok <;> exact retire_C_LI _ _ start.view 10 imm
  obtain ⟨middle, setter, arrow, mem1⟩ := register_step code profile bare start statusMember statusPC statusStep
  have nextProfile := profile.after arrow.same
  have returnMember : returnSite ok ∈ instructionSites := by
    cases ok <;> exact List.getElem_mem (by decide)
  have returnPC : s1.pc = base + BitVec.ofNat 64 (returnSite ok).offset := by
    cases ok <;> simp [s1, returnSite, instructionSites, CPU.advance, CPU.put, pc, BitVec.add_assoc]
  have returnStep : RegisterRetires middle (returnSite ok).encoding.bytes.length
      (returnSite ok).instruction (returnCPU s ok) := by
    have retire := retire_C_JR middle s1 arrow.view 1 _ nextProfile.misaValue
      (by decide +kernel) nextProfile.privilege nextProfile.security
    have link : s1.reg 1 = s.reg 1 := by simp [s1, CPU.advance, CPU.put, CPU.reg]
    dsimp only at retire
    rw [link] at retire
    cases ok <;> exact retire
  obtain ⟨final, returns, endStage, mem2⟩ := register_step code profile bare arrow returnMember returnPC returnStep
  have tailPath : [statusSite ok] ++ [returnSite ok] = if ok then imageSuccess else imageRefusal := by
    cases ok <;> rfl
  exact ⟨final, tailPath ▸ setter.append returns, endStage, mem2.trans mem1⟩

end Snappy.FrameCompressSize.RISCV64
