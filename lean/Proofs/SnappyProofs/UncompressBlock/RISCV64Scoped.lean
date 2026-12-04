import SnappyProofs.UncompressBlock.RISCV64Entry

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event Access)

def InFootprint (p : Placement) (op : Access) : Prop :=
  match op.kind with
  | .fetch => (codeRegion p.code).contains op.address op.size
  | .read => PermittedRead p op.address op.size
  | .write => PermittedWrite p op.address op.size

def ScopedPath (p : Placement) (trace : List Event) (before after : RegisterMachine) : Prop :=
  Path p.code trace before after ∧ (∀ event ∈ trace, ∀ op ∈ event, InFootprint p op) ∧
    after.sailOutput = before.sailOutput

theorem ScopedPath.append {p : Placement} {head tail : List Event} {before mid after : RegisterMachine}
    (first : ScopedPath p head before mid) (second : ScopedPath p tail mid after) :
    ScopedPath p (head ++ tail) before after := by
  refine ⟨first.1.append second.1, ?_, second.2.2.trans first.2.2⟩
  intro event recorded op accessed
  rcases List.mem_append.mp recorded with left | right
  · exact first.2.1 event left op accessed
  · exact second.2.1 event right op accessed

theorem ScopedPath.singleton {call : Invocation} {current : View} {final : RegisterMachine} {site : Site}
    (entry : Entry call)
    (retired : Retirement call.place.code (observed current.registers site) current.machine final)
    (data : ∀ op ∈ dataOperations current.registers.reg site.2.2, InFootprint call.place op)
    (silent : final.sailOutput = current.machine.sailOutput) :
    ScopedPath call.place [observed current.registers site] current.machine final := by
  refine ⟨.next retired (.done _), ?_, silent⟩
  intro event found op accessed
  obtain rfl := List.mem_singleton.mp found
  rcases List.mem_append.mp accessed with fromCode | fromData
  · have fetchOnly : op.kind = .fetch := by
      unfold Snappy.ReadLength.RISCV64.instructionFetch at fromCode
      split at fromCode
      · obtain rfl := List.mem_singleton.mp fromCode
        rfl
      · split at fromCode
        · obtain rfl := List.mem_singleton.mp fromCode
          rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at fromCode
          rcases fromCode with rfl | rfl <;> rfl
    change InFootprint call.place op
    unfold InFootprint
    rw [fetchOnly]
    exact retired.fetch_within entry.codeValid op accessed fetchOnly
  · exact data op fromData

theorem ScopedPath.noData {call : Invocation} {current : View} {final : RegisterMachine} {site : Site}
    (entry : Entry call)
    (retired : Retirement call.place.code (observed current.registers site) current.machine final)
    (data : dataOperations current.registers.reg site.2.2 = [])
    (silent : final.sailOutput = current.machine.sailOutput) :
    ScopedPath call.place [observed current.registers site] current.machine final := by
  refine ScopedPath.singleton entry retired ?_ silent
  rw [data]
  intro op absent
  exact False.elim (List.not_mem_nil absent)

end Snappy.UncompressBlock.RISCV64
