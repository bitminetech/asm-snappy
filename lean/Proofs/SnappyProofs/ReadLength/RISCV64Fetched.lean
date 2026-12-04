import SnappyProofs.ReadLength.RISCV64ReadEncoding
import SnappyProofs.RISCV64Fetch

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def Encoding.fetchWord : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

private theorem siteRVC : ∀ pair ∈ encodingSites,
    match pair.2 with
    | .compressed word => isRVC word = true
    | .base word => isRVC (word.setWidth 16) = false := by
  intro pair known
  simp only [encodingSites, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fetchBitsReviewed {p : Placement} {memory : Memory}
    (image : placedImage p memory) {offset : Nat} {code : Encoding}
    (reviewed : (offset, code) ∈ encodingSites) :
    instructionBits memory (p.codeBase + BitVec.ofNat 64 offset) = code.fetchWord := by
  have width := siteRVC (offset, code) reviewed
  unfold instructionBits
  cases code with
  | compressed word =>
    rw [readCompact image reviewed]
    change isRVC word = true at width
    rw [width]
    rfl
  | base word =>
    rw [wordPrefix, readStandard image reviewed]
    change isRVC (word.setWidth 16) = false at width
    rw [width]
    rfl

/-- The Sail fetch and decoder return the actual reviewed instruction at
the live PC. The instruction-side grants include any full-word fetch over
the compressed leaf's final two trailing bytes. -/
theorem retireReviewed {p : Placement} {memory : Memory} {m t : RegisterMachine}
    {s : CPU} {slot : ReviewedSite} (reviewed : slot ∈ reviewedSites)
    (image : placedImage p memory) (ram : RAMAgrees memory m)
    (regs : RegistersAgree m s) (pc : s.pc = p.codeBase + BitVec.ofNat 64 slot.1)
    (halfAligned : Sail.BitVec.access s.pc 0 = 0#1)
    (profile : Profile m) (bare : BareMachine m)
    (grants : FetchGrants memory m s.pc)
    (decodedStep : (retireScalar slot.2.1.width slot.2.2).run m = .ok true t) :
    retireFetched.run m = .ok (some slot.2.2) t := by
  have enabled := zca_at_misa m _ profile.misa (by decide +kernel)
  have read := fetch_RAM m memory s.pc regs.pc halfAligned enabled bare ram grants
  have expectedBits := fetchBitsReviewed image (reviewedEncoding reviewed)
  rw [pc, expectedBits] at read
  have decode := decodeReviewed m profile reviewed
  cases form : slot.2.1 with
  | compressed word =>
    rw [form] at read decode decodedStep
    exact retireFetched_compressed m t word _ read enabled decode decodedStep
  | base word =>
    rw [form] at read decode decodedStep
    exact retireFetched_base m t word _ read decode decodedStep

def fetchAccesses (pc : Addr) (encoding : Encoding) : Event :=
  if is_aligned_vaddr (.Virtaddr pc) 4 then [⟨.fetch, pc, 4⟩]
  else match encoding with
    | .compressed _ => [⟨.fetch, pc, 2⟩]
    | .base _ => [⟨.fetch, pc, 2⟩, ⟨.fetch, pc + 2#64, 2⟩]

theorem fetchAccesses_schedule (pc : Addr) (encoding : Encoding) :
    fetchAccesses pc encoding = instructionFetch pc encoding.width := by
  have aligned : is_aligned_vaddr (.Virtaddr pc) 4 = decide (pc.toNat % 4 = 0) := by
    unfold is_aligned_vaddr Sail.BitVec.toNatInt
    change (((Int.ofNat pc.toNat).tmod (Int.ofNat 4)) == 0) = _
    have mod : (Int.ofNat pc.toNat).tmod (Int.ofNat 4) = Int.ofNat (pc.toNat % 4) :=
      (Int.ofNat_tmod pc.toNat 4).symm
    rw [mod]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact Int.ofNat_inj
  cases encoding <;> simp [fetchAccesses, instructionFetch, Encoding.width, aligned]

private def registerIndex : regidx → Reg
  | .Regidx r => r

private def dataOperand : instruction → Option (AccessKind × Reg × Addr × Nat)
  | .LOAD (imm, base, _, _, width) =>
    some (.read, registerIndex base, imm.signExtend 64, width.toNat)
  | .STORE (imm, _, base, width) =>
    some (.write, registerIndex base, imm.signExtend 64, width.toNat)
  | .C_LD (imm, base, _) =>
    some (.read, registerIndex (creg2reg_idx base), (imm.append 0#3).setWidth 64, 8)
  | .C_SD (imm, base, _) =>
    some (.write, registerIndex (creg2reg_idx base), (imm.append 0#3).setWidth 64, 8)
  | _ => none

def dataAccesses (s : CPU) (ins : instruction) : Event :=
  match dataOperand ins with
  | some (kind, base, offset, size) => [⟨kind, s.reg base + offset, size⟩]
  | none => []

theorem dataAccesses_agree (s t : CPU) (regs : ∀ r, s.reg r = t.reg r) (ins : instruction) :
    dataAccesses s ins = dataAccesses t ins := by
  unfold dataAccesses
  cases dataOperand ins with
  | none => rfl
  | some operand =>
    obtain ⟨kind, base, offset, size⟩ := operand
    simp only [regs]

/-- Addresses recorded by one successful pinned Sail fetch/decode/retire.
The event's data accesses are resolved from the machine's GPR view. -/
def Retirement (base : Addr) (event : Event) (m t : RegisterMachine) : Prop :=
  ∃ (s : CPU) (slot : ReviewedSite), slot ∈ reviewedSites ∧ RegistersAgree m s ∧
    s.pc = base + BitVec.ofNat 64 slot.1 ∧
    retireFetched.run m = .ok (some slot.2.2) t ∧
    event = fetchAccesses s.pc slot.2.1 ++ dataAccesses s slot.2.2

def FetchedPath (base : Addr) : List Event → RegisterMachine → RegisterMachine → Prop
  | [], m, t => m = t
  | head :: tail, m, t => ∃ middle, Retirement base head m middle ∧ FetchedPath base tail middle t

theorem Retirement.reviewed {p : Placement} {memory : Memory} {m t : RegisterMachine}
    {s : CPU} {slot : ReviewedSite} (member : slot ∈ reviewedSites)
    (image : placedImage p memory) (ram : RAMAgrees memory m)
    (regs : RegistersAgree m s) (pc : s.pc = p.codeBase + BitVec.ofNat 64 slot.1)
    (halfAligned : Sail.BitVec.access s.pc 0 = 0#1)
    (profile : Profile m) (bare : BareMachine m)
    (grants : FetchGrants memory m s.pc)
    (decodedStep : (retireScalar slot.2.1.width slot.2.2).run m = .ok true t) :
    Retirement p.codeBase (fetchAccesses s.pc slot.2.1 ++ dataAccesses s slot.2.2) m t :=
  ⟨s, slot, member, regs, pc,
    retireReviewed member image ram regs pc halfAligned profile bare grants decodedStep, rfl⟩

theorem FetchedPath.refl (base : Addr) (s : RegisterMachine) :
    FetchedPath base [] s s := rfl

theorem FetchedPath.step {base : Addr} {e : Event} {events : List Event}
    {m n t : RegisterMachine} (first : Retirement base e m n) (tail : FetchedPath base events n t) :
    FetchedPath base (e :: events) m t :=
  ⟨n, first, tail⟩

theorem FetchedPath.append {base : Addr} {a b : List Event}
    {m n t : RegisterMachine} (left : FetchedPath base a m n) (right : FetchedPath base b n t) :
    FetchedPath base (a ++ b) m t := by
  induction a generalizing m with
  | nil => exact (show m = n from left).symm ▸ right
  | cons event events ih =>
    obtain ⟨next, ran, remaining⟩ := left
    exact .step ran (ih remaining)

end Snappy.ReadLength.RISCV64
