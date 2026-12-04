import Arm64.Trusted.ISA.Semantics
import SnappyModels.UncompressBlock

namespace Snappy.UncompressBlock.ARM64

open Arm64

def decoded (index : Nat) : Option Instr := decode Image.arm64Words[index]!

def program (base : BitVec 64) : Program :=
  Program.ofWords base Image.arm64Words [] noSyscalls

/-- The executable extent and instruction bytes come from the loader.
Each subsequent instruction fetch uses the active state's live memory. -/
def ImageLoaded (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ index < Image.arm64Words.length,
    let address := base + BitVec.ofNat 64 (4 * index)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = Image.arm64Words[index]!

theorem image_decodes : ∀ index : Fin 95, (decoded index.val).isSome = true := by
  decide +kernel

theorem fetch_word {base : BitVec 64} {memory : Memory} (loaded : ImageLoaded base memory)
    {index : Nat} (inside : index < Image.arm64Words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * index)) = decoded index := by
  obtain ⟨aligned, executable, bytes⟩ := loaded index inside
  have noHook : (program base).externAt? (base + BitVec.ofNat 64 (4 * index)) = none := rfl
  unfold Program.fetchMem
  simp only [noHook, Option.isSome_none, Bool.false_eq_true, ite_false]
  rw [ite_eq_right (fun neq => neq aligned), executable]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bytes, decoded]

theorem live_instruction {base : BitVec 64} {state : State} {index : Nat}
    (inside : index < 95) (running : state.status = .Running)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * index))
    (loaded : ImageLoaded base state.mem) :
    ∃ instruction, decoded index = some instruction ∧
      Step (program base) state ((program base).evalInst instruction state) := by
  have existsDecode := image_decodes ⟨index, inside⟩
  cases selected : decoded index with
  | none => simp [selected] at existsDecode
  | some instruction =>
    refine ⟨instruction, rfl, Step.exec running ?_⟩
    rw [pc, fetch_word loaded inside, selected]

private def displacementTarget (index : Nat) (offset : BitVec 64) : Nat :=
  ((BitVec.ofNat 64 (4 * index) + offset).toNat) / 4

/-- Syntactic successors for the decoded local control flow. RET exits
through the caller's link register and has no local successor. -/
def successors (index : Nat) : List Nat :=
  match decoded index with
  | none | some (.ret _) => []
  | some (.b delta) => [displacementTarget index delta]
  | some (.bCond _ delta) | some (.cbz _ _ _ delta) =>
      [index + 1, displacementTarget index delta]
  | some _ => [index + 1]

/-- Instructions whose successful completion consumes input or writes new
output. Every cycle in the executable image visits such an instruction. -/
def cursorProgress (index : Nat) : Bool :=
  [7, 21, 36, 41, 53, 63, 67, 81, 86].contains index

def controlRanks : List Nat := [
  10, 9, 8, 7, 6, 5, 4, 0, 22, 21, 20, 19, 18, 17, 16, 6,
  5, 4, 3, 2, 1, 0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12,
  11, 10, 9, 8, 0, 12, 11, 10, 7, 0, 10, 9, 8, 6, 10, 9,
  5, 4, 3, 2, 1, 0, 20, 19, 8, 7, 6, 5, 4, 3, 2, 0,
  19, 3, 2, 0, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7,
  1, 0, 10, 9, 6, 1, 0, 8, 7, 3, 2, 1, 0, 1, 0
]

theorem successors_rank :
    ∀ index : Fin 95, ∀ target ∈ successors index.val,
      target < 95 ∧ (cursorProgress index.val = true ∨ controlRanks[target]! < controlRanks[index.val]!) := by
  decide +kernel

theorem rank_bound : ∀ index : Fin 95, controlRanks[index.val]! ≤ 22 := by
  decide +kernel

private def clobberable : Reg → Bool
  | .gpr r => r < 13
  | .xzr => true
  | .sp => false

private def localAddress : AddrMode → Bool
  | .Offset (.gpr r) offset => (r == 0 || r == 1) && offset == 0
  | .PostIndex (.gpr r) amount => (r == 2 || r == 6 || r == 11) &&
      (amount == 1 || amount == 2 || amount == 4 || amount == 8)
  | _ => false

/-- Each instruction is a branch within the image, a return through x30,
or an instruction using only a permitted register destination and address
form. This classifies the instructions used by the leaf, including the
address writeback of its post-indexed accesses. -/
def permitted : Instr → Bool
  | .b _ | .bCond _ _ | .cbz _ _ _ _ => true
  | .ret register => register == .gpr 30#5
  | .addSubImm _ _ dst _ _ _ | .addSubShift _ _ dst _ _ _ _ |
    .logicalImm _ _ dst _ _ | .logicalShift _ _ dst _ _ _ _ |
    .dataProc2 _ _ dst _ _ | .moveWide _ _ dst _ _ | .bitfield _ _ dst _ _ _ =>
      clobberable dst
  | .ldp _ _ first second address => clobberable first && clobberable second && localAddress address
  | .ldr _ _ _ dst address => clobberable dst && localAddress address
  | .str _ _ address => localAddress address
  | _ => false

theorem permitted_image : ∀ index : Fin 95, ((decoded index.val).map permitted) = some true := by
  decide +kernel


/-- Remaining input and not-yet-written output bytes provide the loop
credit. Between byte progress events the finite control-flow rank falls. -/
def instructionCredit (index remaining : Nat) : Nat :=
  23 * remaining + controlRanks[index]!

theorem credit_decreases {index target remaining nextRemaining : Nat}
    (inside : index < 95) (edge : target ∈ successors index)
    (monotone : nextRemaining ≤ remaining)
    (progressConsumes : cursorProgress index = true → nextRemaining < remaining) :
    instructionCredit target nextRemaining < instructionCredit index remaining := by
  have ⟨targetInside, rankOrProgress⟩ := successors_rank ⟨index, inside⟩ target edge
  have destinationRank := rank_bound ⟨target, targetInside⟩
  change controlRanks[target]! ≤ 22 at destinationRank
  unfold instructionCredit
  rcases rankOrProgress with progressed | ranked
  · have consumed := progressConsumes progressed
    omega
  · change controlRanks[target]! < controlRanks[index]! at ranked
    omega

/-- Cost bound for executions whose transitions establish the cursor
invariants. The final RET is charged separately. -/
theorem entry_credit (input output : Nat) :
    instructionCredit 0 (input + output) + 1 = 23 * (input + output) + 11 := by
  rfl

end Snappy.UncompressBlock.ARM64
