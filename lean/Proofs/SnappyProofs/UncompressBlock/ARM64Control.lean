import SnappyProofs.UncompressBlock.ARM64Live

namespace Snappy.UncompressBlock.ARM64

open Arm64

/-- Registers x11 and x12 contain private literal or copy values only while
their contents are dead to control and address calculation. These are the
instruction sites where those registers instead hold live public metadata. -/
def liveEleven : List Nat :=
  [17, 22, 23, 29, 32, 54, 59, 60, 61, 65, 70, 73, 76, 77, 78, 79, 80, 81, 82,
    83, 84, 85, 86, 87, 88]

def liveTwelve : List Nat := [21, 22, 23, 24, 25, 26]

def controlLive (index : Nat) (register : Reg) : Bool :=
  match register with
  | .gpr r => if r == 11#5 then liveEleven.contains index
    else if r == 12#5 then liveTwelve.contains index else true
  | .sp | .xzr => true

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
  | .bitfield _ _ dest source _ _ => [dest, source]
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
      [Reg.gpr 11#5, .gpr 12#5].all fun reg =>
        !(controlLive next reg && !(writesReg instruction).any (fun written => decide (reg = written))) || controlLive site.val reg)).getD false =
      true := by
  decide +kernel

private theorem image_inherited_temps {index next : Nat} {instruction : Instr} {reg : Reg}
    (inside : index < 95) (code : decoded index = some instruction) (edge : next ∈ successors index)
    (temporary : reg ∈ [Reg.gpr 11#5, .gpr 12#5]) (needed : controlLive next reg = true)
    (unchanged : reg ∉ writesReg instruction) :
    controlLive index reg = true := by
  have checked := image_inherited_check ⟨index, inside⟩
  simp only [code, Option.map_some, Option.getD_some, List.all_eq_true] at checked
  have notWritten : (writesReg instruction).any (fun written => decide (reg = written)) = false := by
    apply Bool.eq_false_iff.mpr
    intro any
    obtain ⟨written, occurrence, equal⟩ := List.any_eq_true.mp any
    exact unchanged ((of_decide_eq_true equal).symm ▸ occurrence)
  simpa [needed, notWritten] using checked next edge reg temporary

theorem image_inherited_control {index next : Nat} {instruction : Instr}
    (inside : index < 95) (code : decoded index = some instruction)
    (edge : next ∈ successors index) (register : Reg)
    (needed : controlLive next register = true) (unchanged : register ∉ writesReg instruction) :
    controlLive index register = true := by
  rcases register with n | _ | _
  · by_cases eleven : n = 11#5
    · subst n
      exact image_inherited_temps inside code edge (by simp) needed unchanged
    · by_cases twelve : n = 12#5
      · subst n
        exact image_inherited_temps inside code edge (by simp) needed unchanged
      · simp [controlLive, eleven, twelve]
  · rfl
  · rfl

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
