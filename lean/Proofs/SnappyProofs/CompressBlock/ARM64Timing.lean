import SnappyProofs.CompressBlock.ARM64Trace

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- The integer instructions admitted by the architectural timing
model. Memory addresses and branch directions are tracked separately;
division, environment calls and unclassified instructions are excluded. -/
def timingInstruction : Instr → Bool
  | .ldr .. | .ldp .. | .str .. | .stp ..
  | .moveWide .. | .bitfield .. | .logicalImm .. | .logicalShift ..
  | .addSubImm .. | .addSubShift .. | .b .. | .bCond .. | .cbz .. | .ret .. => true
  | .dataProc2 _ .LSLV .. | .dataProc2 _ .LSRV ..
  | .dataProc2 _ .ASRV .. | .dataProc2 _ .RORV ..
  | .dataProc3 _ .MADD .. | .dataProc3 _ .MSUB .. => true
  | _ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem timingImage : ∀ i : Fin Image.arm64Words.length,
    (decode Image.arm64Words[i]).any timingInstruction = true := by
  decide +kernel

theorem Retirement.timing {base : Addr} {s t : State} {op : Instr}
    (step : Retirement base op s t) : timingInstruction op = true := by
  have selected := timingImage step.index
  rw [step.opcode] at selected
  exact selected

end Snappy.CompressBlock.ARM64
