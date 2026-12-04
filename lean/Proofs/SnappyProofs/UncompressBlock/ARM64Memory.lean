import SnappyProofs.UncompressBlock.ARM64Live

namespace Snappy.UncompressBlock.ARM64

open Arm64

abbrev Address := BitVec 64

def Region (base : Address) (bytes : Nat) (address : Address) : Prop :=
  ∃ offset < bytes, address = base + BitVec.ofNat 64 offset

def sourceSpan (initial : State) : Address := initial.readReg64 (.gpr 0)
def outputSpan (initial : State) : Address := initial.readReg64 (.gpr 1)
def sourceBase (initial : State) : Address := initial.mem.read64 (sourceSpan initial)
def outputBase (initial : State) : Address := initial.mem.read64 (outputSpan initial)
def sourceSize (initial : State) : Nat := (initial.mem.read64 (sourceSpan initial + 8)).toNat
def outputSize (initial : State) : Nat := (initial.mem.read64 (outputSpan initial + 8)).toNat

def CodeByte (initial : State) : Address → Prop := Region initial.pc (4 * Image.arm64Words.length)
def SourceHeaderByte (initial : State) : Address → Prop := Region (sourceSpan initial) 16
def OutputHeaderByte (initial : State) : Address → Prop := Region (outputSpan initial) 16
def SourceByte (initial : State) : Address → Prop := Region (sourceBase initial) (sourceSize initial)
def OutputByte (initial : State) : Address → Prop := Region (outputBase initial) (outputSize initial)
def CommittedByte (initial : State) (produced : Nat) : Address → Prop := Region (outputBase initial) produced

/-- Independent platform grants and nonwrapping pointer extents for the two
Span headers and their storage. The destination's ordinary permission must
also support reading code-produced bytes during backward references. -/
structure CallEntry (initial : State) : Prop where
  running : initial.status = .Running
  image : ImageLoaded initial.pc initial.mem
  codeExtent : initial.pc.toNat + 4 * Image.arm64Words.length ≤ 2 ^ 64
  sourceSpanAligned : (sourceSpan initial).toNat % 8 = 0
  outputSpanAligned : (outputSpan initial).toNat % 8 = 0
  sourceSpanExtent : (sourceSpan initial).toNat + 16 ≤ 2 ^ 64
  outputSpanExtent : (outputSpan initial).toNat + 16 ≤ 2 ^ 64
  sourceSpanReadable : initial.mem.canRead (sourceSpan initial) 16 = true
  outputSpanReadable : initial.mem.canRead (outputSpan initial) 16 = true
  sourceExtent : (sourceBase initial).toNat + sourceSize initial < 2 ^ 64
  outputExtent : (outputBase initial).toNat + outputSize initial < 2 ^ 64
  sourceReadable : initial.mem.canRead (sourceBase initial) (sourceSize initial) = true
  outputReadable : initial.mem.allPerm (·.r) (outputBase initial) (outputSize initial) = true
  outputWritable : initial.mem.canWrite (outputBase initial) (outputSize initial) = true
  outputSeparate : ∀ address, OutputByte initial address →
    ¬ (CodeByte initial address ∨ SourceHeaderByte initial address ∨
        OutputHeaderByte initial address ∨ SourceByte initial address)
  stackAligned : initial.sp.toNat % 16 = 0
  linkAligned : (initial.readReg64 (.gpr 30)).toNat % 4 = 0
  linkExecutable : initial.mem.canExec (initial.readReg64 (.gpr 30)) 4 = true
  linkOutside : ¬ CodeByte initial (initial.readReg64 (.gpr 30))

def CellsUnchangedOutsideOutput (initial current : State) : Prop :=
  ∀ address, ¬ OutputByte initial address → current.mem.cells address = initial.mem.cells address

inductive AccessKind where
  | fetch | read | write
  deriving DecidableEq

structure Access where
  kind : AccessKind
  base : Address
  bytes : Nat
  deriving DecidableEq

/-- Effective memory addresses of the allowed decoded instruction forms.
LDP reads the two adjacent element widths separately in the pinned model. -/
def instructionAccess (state : State) (instruction : Instr) : List Access :=
  ⟨.fetch, state.pc, 4⟩ :: match instruction with
  | .ldr _ size _ _ address => [⟨.read, (evalAddrMode state address).1, size.bytes⟩]
  | .str size _ address => [⟨.write, (evalAddrMode state address).1, size.bytes⟩]
  | .ldp width signed _ _ address =>
    let width := if signed || width == .W32 then 4 else 8
    let base := (evalAddrMode state address).1
    [⟨.read, base, width⟩, ⟨.read, base + BitVec.ofNat 64 width, width⟩]
  | _ => []

def WithinGrant (initial : State) (produced : Nat) (access : Access) : Prop :=
  ∀ address, Region access.base access.bytes address →
    match access.kind with
    | .fetch => CodeByte initial address
    | .read => SourceHeaderByte initial address ∨ OutputHeaderByte initial address ∨
        SourceByte initial address ∨ CommittedByte initial produced address
    | .write => OutputByte initial address

def PermittedConcurrentAccess (initial : State) (other : Access) : Prop :=
  ∀ address, Region other.base other.bytes address →
    ¬ OutputByte initial address ∧ (other.kind = .write →
      ¬ (CodeByte initial address ∨ SourceHeaderByte initial address ∨
          OutputHeaderByte initial address ∨ SourceByte initial address))

def Conflicts (access other : Access) : Prop :=
  ∃ address, Region access.base access.bytes address ∧ Region other.base other.bytes address ∧
    (access.kind = .write ∨ other.kind = .write)

theorem grants_conflict_free {initial : State} {produced : Nat} {access other : Access}
    (producedWithin : produced ≤ outputSize initial) (owned : WithinGrant initial produced access)
    (otherOwned : PermittedConcurrentAccess initial other) : ¬ Conflicts access other := by
  rintro ⟨address, here, there, write⟩
  have h := owned address here
  have otherGrant := otherOwned address there
  rcases access with ⟨kind, base, bytes⟩
  cases kind <;> simp at write
  · exact (otherGrant.2 write) (.inl h)
  · rcases h with sourceHeader | outputHeader | source | committed
    · exact (otherGrant.2 write) (.inr (.inl sourceHeader))
    · exact (otherGrant.2 write) (.inr (.inr (.inl outputHeader)))
    · exact (otherGrant.2 write) (.inr (.inr (.inr source)))
    · obtain ⟨i, inside, eq⟩ := committed
      exact otherGrant.1 ⟨i, by omega, eq⟩
  · exact otherGrant.1 h

theorem loaded_outside_output {initial current : State} (entry : CallEntry initial)
    (unchanged : CellsUnchangedOutsideOutput initial current) :
    ImageLoaded initial.pc current.mem := by
  intro index inside
  let pc := initial.pc + BitVec.ofNat 64 (4 * index)
  have cells (lane : Nat) (small : lane < 4) :
      current.mem.cells (pc + BitVec.ofNat 64 lane) =
        initial.mem.cells (pc + BitVec.ofNat 64 lane) := by
    apply unchanged
    intro output
    apply entry.outputSeparate _ output
    left
    refine ⟨4 * index + lane, by omega, ?_⟩
    simp only [pc, BitVec.ofNat_add, BitVec.add_assoc]
  have h0 : current.mem.cells pc = initial.mem.cells pc := by simpa using cells 0 (by decide)
  have h1 : current.mem.cells (pc + 1#64) = initial.mem.cells (pc + 1#64) := cells 1 (by decide)
  have h2 : current.mem.cells (pc + 2#64) = initial.mem.cells (pc + 2#64) := cells 2 (by decide)
  have h3 : current.mem.cells (pc + 3#64) = initial.mem.cells (pc + 3#64) := cells 3 (by decide)
  obtain ⟨aligned, execute, same⟩ := entry.image index inside
  change initial.mem.canExec pc 4 = true at execute
  change pc.toNat % 4 = 0 ∧ current.mem.canExec pc 4 = true ∧
    current.mem.read32 pc = Image.arm64Words[index]!
  refine ⟨aligned, ?_, ?_⟩
  · simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using execute
  · simpa [Memory.read32, Memory.read8, h0, h1, h2, h3] using same

end Snappy.UncompressBlock.ARM64
