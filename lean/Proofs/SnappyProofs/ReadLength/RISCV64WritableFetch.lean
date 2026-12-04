import SnappyProofs.ReadLength.RISCV64ImageFrame
import SnappyProofs.ReadLength.RISCV64FetchedCursor

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def codeCellsAgree (s : CallState) (memory : Memory) : Prop :=
  ∀ a, s.call.executable.contains a 1 → memory.cells a = s.memory.cells a

/-- The caller's executable mapping survives the separately owned output
stores. The protection grant comes from the trusted physical platform. -/
def WritableFetchGrants (s : CallState) : Prop :=
  ∀ memory m, codeCellsAgree s memory → RAMAgrees memory m → SystemRegistersAgree s.machine m →
    ∀ offset < 74, FetchGrants memory m (s.call.codeBase + BitVec.ofNat 64 offset)

theorem WritableFetchGrants.readOnly {s : CallState} (entry : Entry s) (policy : WritableFetchGrants s) :
    ReadOnlyFetchGrants s := by
  intro m mem env offset bounded
  have ram : RAMAgrees s.memory m := by
    intro a h
    rw [mem]
    exact entry.ram a h
  exact policy s.memory m (fun _ _ => rfl) ram env offset bounded

structure LoadedCursor (s : CallState) (memory : Memory)
    (m : RegisterMachine) (v : CPU) (offset : Nat) : Prop where
  registers : RegistersAgree m v
  pc : v.pc = s.call.codeBase + BitVec.ofNat 64 offset
  image : placedImage s.call memory
  cells : codeCellsAgree s memory
  ram : RAMAgrees memory m
  environment : SystemRegistersAgree s.machine m
  frame : RegisterFrame s.view v

theorem LoadedCursor.ofReadOnly {s : CallState} {m : RegisterMachine} {v : CPU} {offset : Nat}
    (entry : Entry s) (here : ReadOnlyCursor s m v offset) : LoadedCursor s s.memory m v offset := by
  refine ⟨here.regs, here.pc, entry.protection, (fun _ _ => rfl), ?_, here.environment, here.frame⟩
  intro a h
  rw [here.memory]
  exact entry.ram a h

theorem loadedRetirement {s : CallState} (entry : Entry s) (policy : WritableFetchGrants s)
    {memory : Memory} {m t : RegisterMachine} {v : CPU} {reviewed : ReviewedSite}
    (known : reviewed ∈ reviewedSites) (here : LoadedCursor s memory m v reviewed.1)
    (even : (BitVec.ofNat 64 reviewed.1).toNat % 2 = 0)
    (ran : (retireScalar reviewed.2.1.width reviewed.2.2).run m = .ok true t) :
    Retirement s.call.codeBase
      (site s.call.codeBase reviewed.1 reviewed.2.1.width (dataAccesses v reviewed.2.2)) m t := by
  have fits := siteFits _ (reviewedEncoding known)
  have nonempty : 0 < reviewed.2.1.width := by
    cases reviewed.2.1 <;> simp [Encoding.width]
  have bounded : reviewed.1 < 74 := by
    change reviewed.1 + reviewed.2.1.width ≤ 74 at fits
    omega
  have grant := policy memory m here.cells here.ram here.environment reviewed.1 bounded
  rw [← here.pc] at grant
  have retired := Retirement.reviewed known here.image here.ram here.registers here.pc
    (evenAt entry here.pc even) (profileAt entry here.environment) (bareAt entry here.environment) grant ran
  rw [fetchAccesses_schedule, here.pc] at retired
  exact retired

end Snappy.ReadLength.RISCV64
