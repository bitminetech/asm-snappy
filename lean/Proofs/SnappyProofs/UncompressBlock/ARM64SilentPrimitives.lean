import SnappyProofs.UncompressBlock.ARM64Silent
import SnappyProofs.UncompressBlock.ARM64TransferGuards
import SnappyProofs.UncompressBlock.ARM64LengthGuard
import SnappyProofs.UncompressBlock.ARM64Return
import SnappyProofs.UncompressBlock.ARM64Guards

namespace Snappy.UncompressBlock.ARM64

open Arm64

theorem replay_qword_silent {base : Address} {state : State} (literal : Bool)
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * qwordGuardIndex literal)) :
    ∃ trace, MetadataRun base 2 trace [] state (afterQwordGuard literal base state) := by
  obtain ⟨trace, path⟩ := replay_qword_guard literal running loaded pc
  exact ⟨trace, path.silent running (by cases literal <;> decide) pc (by cases literal <;> decide)⟩

theorem replay_byte_silent {base : Address} {state : State} (literal : Bool)
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * byteGuardIndex literal)) :
    ∃ trace, MetadataRun base 1 trace [] state (afterByteGuard literal base state) := by
  obtain ⟨trace, path⟩ := replay_byte_guard literal running loaded pc
  exact ⟨trace, path.silent running (by cases literal <;> decide) pc (by cases literal <;> decide)⟩

theorem replay_length_silent {base : Address} {state : State} (guard : LengthGuard)
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * guard.index)) :
    ∃ trace, MetadataRun base 3 trace [] state (guard.after base state) := by
  obtain ⟨trace, path⟩ := replay_length_guard guard running loaded pc
  exact ⟨trace, path.silent running (by cases guard <;> decide) pc (by cases guard <;> decide)⟩

theorem replay_guard_silent {base : Address} {state : State} (guard : Guard)
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * guard.index)) :
    ∃ trace, MetadataRun base 2 trace [] state (guard.after base state) := by
  obtain ⟨trace, path⟩ := replay_guard guard running loaded pc
  exact ⟨trace, path.silent running (by cases guard <;> decide) pc (by cases guard <;> decide)⟩

theorem replay_return_silent {base : Address} {state : State} (ok : Bool)
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * returnIndex ok)) :
    ∃ trace, MetadataRun base 2 trace [] state (returnState state ok) := by
  obtain ⟨trace, path⟩ := replay_return ok running loaded pc
  exact ⟨trace, path.silent running (by cases ok <;> decide) pc (by cases ok <;> decide)⟩

end Snappy.UncompressBlock.ARM64
