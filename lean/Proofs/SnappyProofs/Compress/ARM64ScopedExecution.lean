import SnappyProofs.Compress.ARM64Functional
import SnappyProofs.Compress.ARM64Scope

namespace Snappy.Compress.ARM64

open Arm64

theorem completed_scope {start : Invocation} (entry : Entry start) {after : State}
    {count : Nat} {trace : List Access} (run : Completes start after count trace) :
    Granted start trace := by
  obtain ⟨shadow, steps, observed, checked, _, _, _, _, _⟩ :=
    executes_functionally entry.scoped_entry
  have localModel : ActualPath start.cpu.pc steps observed (scopedInvocation start).cpu shadow := checked.1
  have permitted := localModel.scoped_grants checked.2.1 entry
  obtain ⟨full, _, real⟩ := localModel.replay checked.2.1 (scoped_refines start)
  have original : (scopedInvocation start).cpu.setMem start.cpu.mem = start.cpu := by
    unfold scopedInvocation
    cases start.cpu
    rfl
  rw [original] at real
  have returned : (shadow.setMem full).pc = start.cpu.readReg64 .lr := checked.2.2
  have later : ¬ CodePC start.cpu.pc (shadow.setMem full).pc := returned.symm ▸ entry.returnOutside
  have finished : ¬ CodePC start.cpu.pc after.pc := run.2.2.symm ▸ entry.returnOutside
  have same := (real.deterministic run.1 later finished).2.2
  exact same ▸ permitted

end Snappy.Compress.ARM64
