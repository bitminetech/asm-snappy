import SnappyProofs.UncompressBlock.ARM64Live

namespace Snappy.UncompressBlock.ARM64

open Arm64

/-- Integer registers whose current values can affect a later address or
control decision before being overwritten. The checker below validates
the register sets and every successor in the decoded image. -/
private def liveRegisters : List (List Reg) := [
  [.gpr 0#5, .gpr 1#5, .gpr 30#5, .xzr],
  [.gpr 1#5, .gpr 2#5, .gpr 3#5, .gpr 30#5, .xzr],
  [.gpr 1#5, .gpr 2#5, .gpr 3#5, .gpr 30#5, .xzr],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 30#5, .xzr],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 30#5, .xzr],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 7#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 7#5, .gpr 8#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 7#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 10#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 10#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 10#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 10#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 12#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 11#5, .gpr 12#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 11#5, .gpr 12#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 12#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 12#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 12#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 7#5, .gpr 8#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 7#5, .gpr 8#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 7#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 7#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 7#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 7#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 7#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 7#5, .gpr 8#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 8#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 8#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 8#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 10#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 2#5, .gpr 3#5, .gpr 4#5, .gpr 5#5, .gpr 6#5, .gpr 9#5, .gpr 11#5, .gpr 30#5],
  [.gpr 5#5, .gpr 6#5, .gpr 30#5],
  [.gpr 30#5],
  [.gpr 30#5],
  [.gpr 30#5],
  [.gpr 30#5],
  [.gpr 30#5]
]

private def liveAt (index : Nat) : List Reg := liveRegisters[index]?.getD []

def controlLive (index : Nat) (register : Reg) : Bool := (liveAt index).any (fun r => decide (r = register))

private theorem controlLive_mem {index : Nat} {register : Reg} :
    controlLive index register = true ↔ register ∈ liveAt index := by
  unfold controlLive
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨r, member, equal⟩ => equal ▸ member, fun h => ⟨register, h, rfl⟩⟩

theorem entryControlLive (reg : Reg) (live : controlLive 0 reg = true) :
    reg ∈ [.x0, .x1, .lr, .xzr] := by
  exact controlLive_mem.mp live

def payloadLoad (index : Nat) : Bool := [36, 41, 80, 85].contains index

def writebackReg : AddrMode → List Reg
  | .PreIndex register _ | .PostIndex register _ => [register]
  | _ => []

def addressRegs : AddrMode → List Reg
  | .RegOffset base index _ _ => [base, index]
  | .Offset base _ | .UnscaledOffset base _ | .PreIndex base _ | .PostIndex base _ => [base]

/-- Operands that can affect control, data addresses, or a non-payload result.
The content register of STR is excluded because the write event carries its
address and width, while the byte value is private. -/
def controlInputs : Instr → List Reg
  | .b _ | .bCond _ _ => []
  | .cbz _ _ reg _ | .ret reg => [reg]
  | .addSubImm _ _ _ source _ _ | .logicalImm _ _ _ source _ => [source]
  | .addSubShift _ _ _ left right _ _ | .logicalShift _ _ _ left right _ _ |
    .dataProc2 _ _ _ left right => [left, right]
  | .moveWide _ .MOVK dest _ _ => [dest]
  | .moveWide _ _ _ _ _ => []
  | .bitfield _ .BFM dest source _ _ => [dest, source]
  | .bitfield _ _ _ source _ _ => [source]
  | .ldr _ _ _ _ address | .ldp _ _ _ _ address | .str _ _ address => addressRegs address
  | _ => []

def writesReg : Instr → List Reg
  | .addSubImm _ _ dest _ _ _ | .logicalImm _ _ dest _ _ | .moveWide _ _ dest _ _ |
    .bitfield _ _ dest _ _ _ | .addSubShift _ _ dest _ _ _ _ |
    .logicalShift _ _ dest _ _ _ _ | .dataProc2 _ _ dest _ _ => [dest]
  | .ldr _ _ _ dest address => dest :: writebackReg address
  | .ldp _ _ first second address => first :: second :: writebackReg address
  | .str _ _ address => writebackReg address
  | _ => []

def payloadDest (index : Nat) (instruction : Instr) : Option Reg :=
  if payloadLoad index then
    match instruction with | .ldr _ _ _ dest _ => some dest | _ => none
  else none

private theorem image_control_input_check :
    ∀ site : Fin 95, ((decoded site.val).map
      (fun instruction => (controlInputs instruction).all (controlLive site.val))).getD false = true := by
  decide +kernel

theorem image_control_inputs {index : Nat} {instruction : Instr}
    (inside : index < 95) (code : decoded index = some instruction) :
    ∀ register ∈ controlInputs instruction, controlLive index register = true := by
  have checked := image_control_input_check ⟨index, inside⟩
  simp only [code, Option.map_some, Option.getD_some, List.all_eq_true] at checked
  exact checked

private theorem image_inherited_check :
    ∀ site : Fin 95, ((decoded site.val).map (fun instruction => (successors site.val).all fun next =>
      (liveAt next).all fun reg =>
        (writesReg instruction).any (fun written => decide (reg = written)) || controlLive site.val reg)).getD false =
      true := by
  decide +kernel

theorem image_inherited_control {index next : Nat} {instruction : Instr}
    (inside : index < 95) (code : decoded index = some instruction)
    (edge : next ∈ successors index) (register : Reg)
    (needed : controlLive next register = true) (unchanged : register ∉ writesReg instruction) :
    controlLive index register = true := by
  have checked := image_inherited_check ⟨index, inside⟩
  simp only [code, Option.map_some, Option.getD_some, List.all_eq_true] at checked
  have used : register ∈ liveAt next := controlLive_mem.mp needed
  have stay := checked next edge register used
  have notWritten : (writesReg instruction).any (fun written => decide (register = written)) = false := by
    apply Bool.eq_false_iff.mpr
    intro any
    obtain ⟨written, occurrence, equal⟩ := List.any_eq_true.mp any
    exact unchanged ((of_decide_eq_true equal).symm ▸ occurrence)
  simpa only [notWritten, Bool.false_or] using stay

private theorem image_payload_dead_check :
    ∀ site : Fin 95, ((decoded site.val).map (fun instruction =>
      (successors site.val).all fun next =>
        ((payloadDest site.val instruction).map (fun reg => !controlLive next reg)).getD true)).getD false =
      true := by
  decide +kernel

theorem image_payload_dead {index next : Nat} {instruction : Instr} {reg : Reg}
    (inside : index < 95) (code : decoded index = some instruction) (edge : next ∈ successors index)
    (payload : payloadDest index instruction = some reg) :
    controlLive next reg = false := by
  have checked := image_payload_dead_check ⟨index, inside⟩
  simp only [code, Option.map_some, Option.getD_some, List.all_eq_true] at checked
  simpa [payload] using checked next edge

private def payloadOperands : Instr → Bool
  | .ldr _ _ _ (.gpr register) (.PostIndex (.gpr base) _) =>
    (register == 11#5 && base == 2#5) || (register == 12#5 && base == 11#5)
  | _ => false

theorem image_payload_source :
    ∀ site : Fin 95, payloadLoad site.val = true →
      ((decoded site.val).map payloadOperands).getD false = true := by
  decide +kernel

end Snappy.UncompressBlock.ARM64
