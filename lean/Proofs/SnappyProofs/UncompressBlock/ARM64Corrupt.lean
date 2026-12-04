import SnappyProofs.UncompressBlock.ARM64Return
import SnappyProofs.UncompressBlock.ARM64Permissions

namespace Snappy.UncompressBlock.ARM64

open Arm64

def CorruptResult (initial final : State) : Prop :=
  final.readReg64 (.gpr 0) = (returnStatus false).zeroExtend 64 ∧
  final.pc = final.readReg64 (.gpr 30) ∧
  CellsUnchangedOutsideOutput initial final ∧ PermissionsUnchanged initial final ∧
  final.status = .Running

end Snappy.UncompressBlock.ARM64
