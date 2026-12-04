import SnappyProofs.Uncompress.ARM64Machine

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (AccessKind)

structure Operand where
  kind : AccessKind
  register : Reg
  offset : Addr
  width : Nat
  deriving DecidableEq

def addressing : AddrMode → Option (Reg × Addr)
  | .Offset reg offset | .PreIndex reg offset => some (reg, offset)
  | .PostIndex reg _ => some (reg, 0)
  | _ => none

def operand (kind : AccessKind) (width : Nat) (mode : AddrMode) : Option (List Operand) :=
  (addressing mode).map fun (reg, offset) => [⟨kind, reg, offset, width⟩]

def pairOperands (kind : AccessKind) (width : Nat) (mode : AddrMode) : Option (List Operand) :=
  (addressing mode).map fun (reg, offset) =>
    [⟨kind, reg, offset, width⟩, ⟨kind, reg, offset + BitVec.ofNat 64 width, width⟩]

def operands : Instr → Option (List Operand)
  | .ldr _ width _ _ mode => operand .read width.bytes mode
  | .str width _ mode => operand .write width.bytes mode
  | .ldp width signed _ _ mode => pairOperands .read (if signed || width == .W32 then 4 else 8) mode
  | .stp width _ _ mode => pairOperands .write (if width == .W32 then 4 else 8) mode
  | _ => some []

def Operand.access (s : State) (info : Operand) : Access :=
  ⟨info.kind, s.readReg64 info.register + info.offset, info.width⟩

private theorem addressing_effect {mode : AddrMode} {reg : Reg} {offset : Addr}
    (selected : addressing mode = some (reg, offset)) (s : State) :
    (evalAddrMode s mode).1 = s.readReg64 reg + offset := by
  cases mode <;> simp [addressing] at selected
  all_goals
    obtain ⟨rfl, rfl⟩ := selected
    simp [evalAddrMode]

private theorem operand_shape {kind : AccessKind} {width : Nat} {mode : AddrMode} {plan : List Operand}
    (selected : operand kind width mode = some plan) (s : State) :
    plan.map (Operand.access s) = [⟨kind, (evalAddrMode s mode).1, width⟩] := by
  unfold operand at selected
  cases enc : addressing mode with
  | none => simp [enc] at selected
  | some pair =>
    obtain ⟨reg, offset⟩ := pair
    have eq := addressing_effect enc s
    rw [enc, Option.map_some] at selected
    cases selected
    simp [Operand.access, eq]

private theorem pair_shape {kind : AccessKind} {width : Nat} {mode : AddrMode} {plan : List Operand}
    (selected : pairOperands kind width mode = some plan) (s : State) :
    plan.map (Operand.access s) =
      [⟨kind, (evalAddrMode s mode).1, width⟩,
        ⟨kind, (evalAddrMode s mode).1 + BitVec.ofNat 64 width, width⟩] := by
  unfold pairOperands at selected
  cases enc : addressing mode with
  | none => simp [enc] at selected
  | some pair =>
    obtain ⟨reg, offset⟩ := pair
    have eq := addressing_effect enc s
    rw [enc, Option.map_some] at selected
    cases selected
    simp [Operand.access, eq, BitVec.add_assoc]

theorem instruction_access_shape {inst : Instr} {plan : List Operand} (s : State)
    (project : operands inst = some plan) :
    instructionAccess s inst = ⟨.fetch, s.pc, 4⟩ :: plan.map (Operand.access s) := by
  cases inst <;> try (cases project; rfl)
  case ldr _ width _ _ mode =>
    exact congrArg (⟨.fetch, s.pc, 4⟩ :: ·) (operand_shape project s).symm
  case str width _ mode =>
    exact congrArg (⟨.fetch, s.pc, 4⟩ :: ·) (operand_shape project s).symm
  case ldp width signed _ _ mode =>
    exact congrArg (⟨.fetch, s.pc, 4⟩ :: ·) (pair_shape project s).symm
  case stp width _ _ mode =>
    exact congrArg (⟨.fetch, s.pc, 4⟩ :: ·) (pair_shape project s).symm

def memoryOperands (site : Nat) : List Operand :=
  let read (reg : Reg) (offset : Addr) : Operand := ⟨.read, reg, offset, 8⟩
  let write (reg : Reg) (offset : Addr) : Operand := ⟨.write, reg, offset, 8⟩
  match site with
  | 0 => [write .sp (-128), write .sp (-120)]
  | 2 => [write .sp 16, write .sp 24]
  | 3 => [write .sp 32, write .sp 40]
  | 4 => [write .sp 48, write .sp 56]
  | 5 => [write .sp 64, write .sp 72]
  | 6 => [write .sp 80, write .sp 88]
  | 8 => [read .x0 8]
  | 10 => [read .x0 16]
  | 11 => [write .sp 96, write .sp 104]
  | 16 => [read .sp 112, read .sp 120]
  | 17 => [read .x19 0]
  | 22 => [read .sp 96, read .sp 104]
  | 25 => [write .sp 96, write .sp 104]
  | 27 => [write .sp 112, write .sp 120]
  | 32 => [read .sp 120]
  | 34 => [write .x19 8, write .x19 16]
  | 38 => [read .sp 80, read .sp 88]
  | 39 => [read .sp 64, read .sp 72]
  | 40 => [read .sp 48, read .sp 56]
  | 41 => [read .sp 32, read .sp 40]
  | 42 => [read .sp 16, read .sp 24]
  | 43 => [read .sp 0, read .sp 8]
  | _ => []

theorem exact_shapes : ∀ site : Fin Image.arm64Words.length,
    (decoded site).bind operands = some (memoryOperands site.val) := by
  decide +kernel

def wrapperEvent (site : Fin Image.arm64Words.length) (s : State) : List Access :=
  ⟨.fetch, s.pc, 4⟩ :: (memoryOperands site.val).map (Operand.access s)

theorem wrapper_access {site : Fin Image.arm64Words.length} {s : State} {inst : Instr}
    (code : decoded site = some inst) : instructionAccess s inst = wrapperEvent site s := by
  have shape := exact_shapes site
  rw [code] at shape
  exact instruction_access_shape s shape

end Snappy.Uncompress.ARM64
