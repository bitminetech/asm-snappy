import Arm64.Trusted.ISA.Decode
import SnappyModels.ReadLength

namespace Snappy.ReadLength.ARM64

/-- Every instruction word in the leaf's linked entry is accepted by the pinned ARM64 decoder. -/
theorem decodes : Image.arm64Words.all (fun word => (Arm64.decode word).isSome) = true := by
  decide +kernel

open Arm64 (Instr)

/-- Instruction operands and branch displacements for the exact entry image. -/
def instructions : List Instr := [
  .ldp .W64 false .x2 .x3 (.Offset .x0 0),
  .moveWide .W64 .MOVZ .x4 0 0,
  .moveWide .W64 .MOVZ .x5 0 0,
  .moveWide .W64 .MOVZ .x6 0 0,
  .addSubShift .W64 .SUBS .xzr .x6 .x3 .LSL 0,
  .bCond .CS 0x44,
  .ldr .W32 .B8 false .x7 (.RegOffset .x2 .x6 .UXTX 0),
  .addSubImm .W64 .ADD .x6 .x6 1 false,
  .addSubImm .W64 .SUBS .xzr .x5 28 false,
  .bCond .NE 12,
  .addSubImm .W64 .SUBS .xzr .x7 16 false,
  .bCond .CS 44,
  .logicalImm .W64 .AND .x8 .x7 127,
  .dataProc2 .W64 .LSLV .x8 .x8 .x5,
  .logicalShift .W64 .ORR .x4 .x4 .x8 .LSL 0,
  .addSubImm .W64 .SUBS .xzr .x7 128 false,
  .bCond .CC 12,
  .addSubImm .W64 .ADD .x5 .x5 7 false,
  .b (-56),
  .stp .W64 .x4 .x6 (.Offset .x1 0),
  .moveWide .W64 .MOVZ .x0 0 0,
  .ret .lr,
  .moveWide .W64 .MOVZ .x0 2 0,
  .ret .lr
]

theorem decodes_as_expected : Image.arm64Words.map Arm64.decode = instructions.map some := by
  decide +kernel

end Snappy.ReadLength.ARM64
