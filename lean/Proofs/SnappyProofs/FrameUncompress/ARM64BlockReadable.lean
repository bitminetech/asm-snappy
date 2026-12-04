import SnappyProofs.FrameUncompress.ARM64CalleeTrace
import SnappyProofs.ARM64Memory

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.UncompressBlock.ARM64 (Access TracedSteps permitted permitted_image decoded)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem sizeKeepsReadable (s : State) (size : MemWidth) (base addr value : Addr) (width : Nat)
    (readable : s.mem.canRead addr width = true) :
    (s.mem.writeSized size base value).canRead addr width = true := by
  cases size
  case B8 => exact write8_preserves_readability _ _ _ _ _ readable
  case X64 => exact write64_keeps_readable _ _ _ _ _ readable
  all_goals
    simp only [Memory.writeSized, Memory.write16, Memory.write32]
    repeat' (first | exact readable | apply write8_preserves_readability)

private theorem blockInstructionReadable (base : Addr) (s : State) (instruction : Instr)
    (allowed : permitted instruction = true) (addr : Addr) (width : Nat)
    (readable : s.mem.canRead addr width = true) :
    ((Snappy.UncompressBlock.ARM64.program base).evalInst instruction s).mem.canRead addr width = true := by
  have writeback (middle : State) (wb : Option (Reg × Addr))
      (read : middle.mem.canRead addr width = true) :
      (match wb with | some (reg, value) => middle.writeReg64 reg value | none => middle).mem.canRead addr width = true := by
    cases wb with
    | none => exact read
    | some pair => cases pair; exact read
  have flags (middle : State) (ps : Option PState) (prior : middle.mem.canRead addr width = true) :
      (match ps with | some next => middle.setPState next | none => middle).mem.canRead addr width = true := by
    cases ps <;> exact prior
  cases instruction <;> simp only [permitted, Bool.false_eq_true] at allowed
  case str size reg mode =>
    simp only [Program.evalInst, execInstWithSvc, execStr]
    split
    · exact readable
    · split
      · exact readable
      · let middle := s.setMem (s.mem.writeSized size (evalAddrMode s mode).1 (s.readReg64 reg))
        exact writeback middle (evalAddrMode s mode).2 (sizeKeepsReadable s size (evalAddrMode s mode).1
          addr (s.readReg64 reg) width readable)
  case ldr w size signed reg mode =>
    simp only [Program.evalInst, execInstWithSvc, execLdr]
    split
    · exact readable
    · split
      · exact readable
      · exact writeback s (evalAddrMode s mode).2 readable
  case ldp w signed first second mode =>
    cases w <;> cases signed <;>
      simp only [Program.evalInst, execInstWithSvc, execLdp, Bool.false_eq_true, ite_true, ite_false] <;>
      split <;> first | exact readable | (split <;> first | exact readable | exact writeback s (evalAddrMode s mode).2 readable)
  all_goals
    simp only [Program.evalInst, execInstWithSvc]
    first
    | exact readable
    | exact flags _ _ readable
    | repeat' (first | exact readable | split)

theorem blockKeepsReadable {base : Addr} {before after : State} {count : Nat} {trace : List Access}
    (path : TracedSteps base count trace before after) (addr : Addr) (width : Nat)
    (readable : before.mem.canRead addr width = true) : after.mem.canRead addr width = true := by
  induction path with
  | done _ => exact readable
  | @step state _ instruction _ _ site _ _ _ ih =>
    obtain ⟨index, within, _, code⟩ := site
    have supported := permitted_image ⟨index, within⟩
    change ((Snappy.UncompressBlock.ARM64.decoded index).map permitted) = some true at supported
    rw [code, Option.map_some] at supported
    exact ih (blockInstructionReadable base state instruction (Option.some.inj supported) addr width readable)

end Snappy.FrameUncompress.ARM64
