import SnappyProofs.CompressSize.RISCV64Linked

noncomputable section

namespace Snappy.CompressSize.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

theorem DecodeProfile.after {m after : RegisterMachine} (profile : DecodeProfile m)
    (same : SystemRegistersAgree m after) : DecodeProfile after := by
  exact ⟨(same .misa (by unfold IsSystemRegister; decide +kernel)).trans profile.misaValue,
    (same .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans profile.privilege,
    (same .mseccfg (by unfold IsSystemRegister; decide +kernel)).trans profile.security⟩

theorem bare_after {m after : RegisterMachine} (bare : BareMachine m)
    (same : SystemRegistersAgree m after) : BareMachine after := by
  refine ⟨(same .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans bare.privilege, ?_⟩
  obtain ⟨value, lookup, status⟩ := bare.status
  exact ⟨value, (same .mstatus (by unfold IsSystemRegister; decide +kernel)).trans lookup, status⟩

/-- The image and the actual physical fetch grants at each of its instruction starts.
The physical grant proof may use any unchanged system registers of the caller. -/
structure CallCode (entry : RegisterMachine) (memory : Memory) (base : Addr) : Prop where
  image : ∀ site ∈ sites, LoadedSite memory (base + BitVec.ofNat 64 site.offset) site
  aligned : ∀ site ∈ sites, Sail.BitVec.access (base + BitVec.ofNat 64 site.offset) 0 = 0#1
  granted : ∀ state, SystemRegistersAgree entry state → ∀ site ∈ sites,
    FetchGrants memory state (base + BitVec.ofNat 64 site.offset)

def FetchedRun (base : Addr) : RegisterMachine → List Site → RegisterMachine → Prop
  | state, [], final => state = final
  | state, site :: rest, final =>
    ∃ after, state.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) ∧
      retireFetched.run state = .ok (some site.instruction) after ∧ FetchedRun base after rest final

theorem FetchedRun.done (base : Addr) (state : RegisterMachine) : FetchedRun base state [] state :=
  rfl

theorem FetchedRun.step {base : Addr} {state after final : RegisterMachine}
    {site : Site} {rest : List Site}
    (pc : state.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (retires : retireFetched.run state = .ok (some site.instruction) after)
    (tail : FetchedRun base after rest final) : FetchedRun base state (site :: rest) final :=
  ⟨after, pc, retires, tail⟩

theorem FetchedRun.append {base : Addr} {start middle final : RegisterMachine}
    {first rest : List Site} (head : FetchedRun base start first middle)
    (tail : FetchedRun base middle rest final) : FetchedRun base start (first ++ rest) final := by
  induction first generalizing start with
  | nil =>
    change start = middle at head
    exact head.symm ▸ tail
  | cons site remaining ih =>
    obtain ⟨after, pc, retired, following⟩ := head
    exact FetchedRun.step pc retired (ih following)

theorem FetchedRun.deterministic {base : Addr} {start left right : RegisterMachine}
    {path : List Site} (first : FetchedRun base start path left)
    (second : FetchedRun base start path right) : left = right := by
  induction path generalizing start with
  | nil =>
    change start = left at first
    change start = right at second
    exact first.symm.trans second
  | cons site rest ih =>
    obtain ⟨lNext, _, retired, tail⟩ := first
    obtain ⟨rNext, _, retired', tail'⟩ := second
    have next := EStateM.Result.ok.inj (retired.symm.trans retired')
    rw [← next.2] at tail'
    exact ih tail tail'

/-- A certified decoded transition at the correct live PC supplies one actual
Sail fetch and retirement for an instruction of the linked image. -/
theorem fetch_step {entry state after : RegisterMachine} {memory : Memory} {base : Addr}
    (code : CallCode entry memory base) (profile : DecodeProfile entry)
    (bare : BareMachine entry) (same : SystemRegistersAgree entry state)
    (ram : RAMAgrees memory state) {site : Site} (member : site ∈ sites)
    (pc : state.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (retires : (retireScalar site.encoding.bytes.length site.instruction).run state = .ok true after) :
    retireFetched.run state = .ok (some site.instruction) after :=
  retire_loaded_site state after memory _ member (code.image site member) pc
    (code.aligned site member) (profile.after same) (bare_after bare same) ram
    (code.granted state same site member) retires

def imagePrefix : List Site := sites.take 4
def imageArithmetic : List Site := (sites.drop 4).take 13
def imageStore : List Site := (sites.drop 17).take 1
def imageSuccess : List Site := (sites.drop 18).take 2
def imageRefusal : List Site := sites.drop 20

/-- The model's executable footprint includes the final two bytes in the
last aligned word fetch. The instruction image itself is sixty-two bytes. -/
def ImageByte (base address : Addr) : Prop :=
  ∃ i < 64, address = base + BitVec.ofNat 64 i

def CodeOutputDisjoint (base output : Addr) : Prop :=
  ∀ address, ImageByte base address → ∀ i < 8, address ≠ output + BitVec.ofNat 64 i

private theorem siteOffsetBound {site : Site} (member : site ∈ sites) : site.offset < 61 := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem write64_cells_outside (memory : Memory) (output address value : Addr)
    (outside : ∀ i < 8, address ≠ output + BitVec.ofNat 64 i) :
    (memory.write64 output value).cells address = memory.cells address := by
  have h0 : address ≠ output + 0#64 := outside 0 (by decide)
  have h1 : address ≠ output + 1#64 := outside 1 (by decide)
  have h2 : address ≠ output + 2#64 := outside 2 (by decide)
  have h3 : address ≠ output + 3#64 := outside 3 (by decide)
  have h4 : address ≠ output + 4#64 := outside 4 (by decide)
  have h5 : address ≠ output + 5#64 := outside 5 (by decide)
  have h6 : address ≠ output + 6#64 := outside 6 (by decide)
  have h7 : address ≠ output + 7#64 := outside 7 (by decide)
  have zero : address ≠ output := by simpa using h0
  simp [Arm64.Memory.write64, Arm64.Memory.write8, zero, h1, h2, h3, h4, h5, h6, h7]

set_option maxHeartbeats 2500000 in
set_option linter.unusedSimpArgs false in
theorem CallCode.after_store {entry : RegisterMachine} {memory : Memory} {base output : Addr}
    (code : CallCode entry memory base) (disjoint : CodeOutputDisjoint base output) (value : Addr) :
    CallCode entry (memory.write64 output value) base := by
  let changed := memory.write64 output value
  have cells (site : Site) (member : site ∈ sites) (i : Nat) (small : i < 4) :
      changed.cells (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i) =
        memory.cells (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i) := by
    apply write64_cells_outside
    apply disjoint
    refine ⟨site.offset + i, ?_, ?_⟩
    · have inside := siteOffsetBound member
      omega
    · rw [BitVec.ofNat_add, BitVec.add_assoc]
  have all (site : Site) (member : site ∈ sites) :
      let pc := base + BitVec.ofNat 64 site.offset
      changed.read16 pc = memory.read16 pc ∧ changed.read32 pc = memory.read32 pc ∧
        changed.canExec pc 2 = memory.canExec pc 2 ∧
        changed.canExec pc 4 = memory.canExec pc 4 ∧
        changed.canExec (pc + 2#64) 2 = memory.canExec (pc + 2#64) 2 := by
    let pc := base + BitVec.ofNat 64 site.offset
    have h0 : changed.cells pc = memory.cells pc := by simpa [pc] using cells site member 0 (by decide)
    have h1 : changed.cells (pc + 1#64) = memory.cells (pc + 1#64) := cells site member 1 (by decide)
    have h2 : changed.cells (pc + 2#64) = memory.cells (pc + 2#64) := cells site member 2 (by decide)
    have h3 : changed.cells (pc + 3#64) = memory.cells (pc + 3#64) := cells site member 3 (by decide)
    simp only [pc, BitVec.add_assoc] at h0 h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Arm64.Memory.read16, Arm64.Memory.read32, Arm64.Memory.read8, Arm64.Memory.canExec,
        Arm64.Memory.allPerm, Arm64.Memory.perm, BitVec.add_assoc, h0, h1, h2, h3]
  refine ⟨?_, code.aligned, ?_⟩
  · intro site member
    have loaded := code.image site member
    obtain ⟨low, word, _, _, _⟩ := all site member
    unfold LoadedSite at loaded ⊢
    cases shape : site.encoding with
    | compressed bits =>
      rw [shape] at loaded
      change memory.read16 (base + BitVec.ofNat 64 site.offset) = bits at loaded
      exact low.trans loaded
    | base bits =>
      rw [shape] at loaded
      change memory.read32 (base + BitVec.ofNat 64 site.offset) = bits at loaded
      exact word.trans loaded
  · intro state same site member
    obtain ⟨low, _, halfExec, wordExec, highExec⟩ := all site member
    have grant := code.granted state same site member
    constructor
    · intro aligned
      have actual := grant.aligned aligned
      exact ⟨actual.physical, actual.ordinary, wordExec.trans actual.executable⟩
    · intro unaligned
      have actual := grant.lower unaligned
      exact ⟨actual.physical, actual.ordinary, halfExec.trans actual.executable⟩
    · intro unaligned wide
      have priorWide : isRVC (memory.read16 (base + BitVec.ofNat 64 site.offset)) = false := by
        rwa [low] at wide
      have actual := grant.upper unaligned priorWide
      exact ⟨actual.physical, actual.ordinary, highExec.trans actual.executable⟩

end Snappy.CompressSize.RISCV64
