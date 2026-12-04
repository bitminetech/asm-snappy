import SnappyProofs.UncompressBlock.X86_64Call
import SnappyProofs.UncompressBlock.X86_64WriteTrace

namespace Snappy.UncompressBlock.X86_64

open X86

theorem completed_writes_owned {initial : CallState} {final : Cpu} {trace : List (List Access)}
    (entry : CallEntry initial) (execution : Completed initial final trace) :
    ∀ address ∈ allWrites trace, OutputByte initial.cpu address := by
  obtain ⟨owned, committed, fits⟩ := (completed_correct entry execution).memory
  obtain ⟨actual, logged, addresses⟩ := execution.1.write_history
  have same : owned = actual := List.append_cancel_right (committed.symm.trans logged)
  subst owned
  intro address used
  obtain ⟨pair, present, equal⟩ := List.mem_map.mp ((addresses address).mp used)
  exact equal ▸ fits pair present

end Snappy.UncompressBlock.X86_64
