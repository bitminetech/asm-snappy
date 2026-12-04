import SnappyProofs.Crc32c.RISCV64Linked

noncomputable section

namespace Snappy.Crc32c.RISCV64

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

end Snappy.Crc32c.RISCV64
