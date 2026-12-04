import SnappyProofs.UncompressBlock.X86_64Live
import SnappyReference.Block

namespace Snappy.UncompressBlock.X86_64

open X86

structure Grants where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop

structure CallState where
  cpu : Cpu
  grants : Grants

def Region (base : Val) (length : Nat) (address : Val) : Prop :=
  ∃ index < length, address = base + BitVec.ofNat 64 index

def ValidRegion (base : Val) (length : Nat) : Prop :=
  base.toNat + length ≤ 2 ^ 64 ∧
    ∀ address, Region base length address → canonical address = true

def sourceHeader (initial : Cpu) : Val := initial.regs.rdi
def outputHeader (initial : Cpu) : Val := initial.regs.rsi
def sourceBase (initial : Cpu) : Val := initial.mem.readSize .q (sourceHeader initial)
def outputBase (initial : Cpu) : Val := initial.mem.readSize .q (outputHeader initial)
def sourceSize (initial : Cpu) : Nat := (initial.mem.readSize .q (sourceHeader initial + 8)).toNat
def outputSize (initial : Cpu) : Nat := (initial.mem.readSize .q (outputHeader initial + 8)).toNat
def callerLink (initial : Cpu) : Val := initial.mem.readSize .q initial.regs.rsp

def CodeByte (initial : Cpu) : Val → Prop := Region initial.rip 385
def SourceHeaderByte (initial : Cpu) : Val → Prop := Region (sourceHeader initial) 16
def OutputHeaderByte (initial : Cpu) : Val → Prop := Region (outputHeader initial) 16
def SourceByte (initial : Cpu) : Val → Prop := Region (sourceBase initial) (sourceSize initial)
def OutputByte (initial : Cpu) : Val → Prop := Region (outputBase initial) (outputSize initial)
def StackByte (initial : Cpu) : Val → Prop := Region initial.regs.rsp 8

/-- The local function uses the System V core convention. Code and the
borrowed spans and return word are mapped by the caller and loader. -/
structure CallEntry (initial : CallState) : Prop where
  running : initial.cpu.ms = none
  code : ImageLoaded initial.cpu.rip initial.cpu.mem
  codeExtent : ValidRegion initial.cpu.rip 385
  srcHeaderExtent : ValidRegion (sourceHeader initial.cpu) 16
  dstHeaderExtent : ValidRegion (outputHeader initial.cpu) 16
  sourceExtent : ValidRegion (sourceBase initial.cpu) (sourceSize initial.cpu)
  outputExtent : ValidRegion (outputBase initial.cpu) (outputSize initial.cpu)
  stackExtent : ValidRegion initial.cpu.regs.rsp 8
  sourceEnd : (sourceBase initial.cpu).toNat + sourceSize initial.cpu < 2 ^ 64
  outputEnd : (outputBase initial.cpu).toNat + outputSize initial.cpu < 2 ^ 64
  stackEnd : initial.cpu.regs.rsp.toNat + 8 < 2 ^ 64
  sourceHeaderAligned : (sourceHeader initial.cpu).toNat % 8 = 0
  outputHeaderAligned : (outputHeader initial.cpu).toNat % 8 = 0
  stackAligned : initial.cpu.regs.rsp.toNat % 16 = 8
  directionClear : initial.cpu.flags.df = false
  read : ∀ address, SourceHeaderByte initial.cpu address ∨ OutputHeaderByte initial.cpu address ∨
    SourceByte initial.cpu address ∨ StackByte initial.cpu address → initial.grants.readable address
  write : ∀ address, OutputByte initial.cpu address → initial.grants.writable address
  readOutput : ∀ address, OutputByte initial.cpu address → initial.grants.readable address
  execute : ∀ address, CodeByte initial.cpu address → initial.grants.executable address
  stackReturnCanonical : canonical (callerLink initial.cpu) = true
  stackReturnExecutable : initial.grants.executable (callerLink initial.cpu)
  stackReturnOutside : ¬ CodeByte initial.cpu (callerLink initial.cpu)
  outputSeparate : ∀ address, OutputByte initial.cpu address →
    ¬ (CodeByte initial.cpu address ∨ SourceHeaderByte initial.cpu address ∨ OutputHeaderByte initial.cpu address ∨
      SourceByte initial.cpu address ∨ StackByte initial.cpu address)

def sourceBytes (initial : Cpu) : List UInt8 :=
  (List.range (sourceSize initial)).map fun index =>
    UInt8.ofBitVec (initial.mem.read (sourceBase initial + BitVec.ofNat 64 index))

def reference (initial : Cpu) : Except SnappyReference.Refusal ByteArray :=
  SnappyReference.uncompressBlock (sourceBytes initial) (outputSize initial)

/-- Every byte written since entry belongs to the output span. The model's
memory is a last-write-first history, so the new prefix records writes even
when the byte value agrees with an earlier value. -/
def CellsUnchangedOutsideOutput (initial current : Cpu) : Prop :=
  ∃ written : List (Val × BitVec 8), current.mem.bytes = written ++ initial.mem.bytes ∧
    ∀ update ∈ written, OutputByte initial update.1

theorem CellsUnchangedOutsideOutput.of_memory {initial current : Cpu}
    (same : current.mem = initial.mem) : CellsUnchangedOutsideOutput initial current := by
  exact ⟨[], congrArg Mem.bytes same, by simp⟩

theorem CellsUnchangedOutsideOutput.relocate {initial current final : Cpu}
    (unchanged : CellsUnchangedOutsideOutput initial current) (same : final.mem = current.mem) :
    CellsUnchangedOutsideOutput initial final := by
  obtain ⟨written, bytes, owned⟩ := unchanged
  exact ⟨written, (congrArg Mem.bytes same).trans bytes, owned⟩

theorem CellsUnchangedOutsideOutput.read_eq {initial current : Cpu}
    (unchanged : CellsUnchangedOutsideOutput initial current) (address : Val)
    (outside : ¬ OutputByte initial address) :
    current.mem.read address = initial.mem.read address := by
  obtain ⟨written, bytes, owned⟩ := unchanged
  unfold Mem.read
  rw [bytes, List.find?_append]
  have absent : written.find? (fun pair => pair.1 == address) = none := by
    apply List.find?_eq_none.mpr
    intro pair occurs
    have distinct : pair.1 ≠ address := by
      intro equal
      exact outside (equal ▸ owned pair occurs)
    simp [distinct]
  rw [absent]
  rfl

def writesSince (initial current : Cpu) : List Val :=
  (current.mem.bytes.take (current.mem.bytes.length - initial.mem.bytes.length)).map Prod.fst

theorem writesSince_eq {initial current : Cpu} {updates : List (Val × BitVec 8)}
    (bytes : current.mem.bytes = updates ++ initial.mem.bytes) :
    writesSince initial current = updates.map Prod.fst := by
  unfold writesSince
  rw [bytes, List.length_append, Nat.add_sub_cancel]
  simp

def InitializedOutput (initial current : Cpu) (count : Nat) : Prop :=
  ∀ index < count, outputBase initial + BitVec.ofNat 64 index ∈ writesSince initial current

theorem InitializedOutput.empty (initial current : Cpu) : InitializedOutput initial current 0 := by
  intro index impossible
  omega

theorem InitializedOutput.relocate {initial current final : Cpu} {count : Nat}
    (initialized : InitializedOutput initial current count) (same : final.mem = current.mem) :
    InitializedOutput initial final count := by
  intro index inside
  unfold writesSince
  rw [same]
  exact initialized index inside

structure LoopEntry (initial current : Cpu) (consumed : Nat) (produced : ByteArray) : Prop where
  atTag : current.rip = initial.rip + 23
  running : current.ms = none
  sourceWithin : consumed ≤ sourceSize initial
  outputWithin : produced.size ≤ outputSize initial
  sourceCursor : current.regs.rdx = sourceBase initial + BitVec.ofNat 64 consumed
  sourceEnd : current.regs.r8 = sourceBase initial + BitVec.ofNat 64 (sourceSize initial)
  outputStart : current.regs.r9 = outputBase initial
  outputEnd : current.regs.r10 = outputBase initial + BitVec.ofNat 64 (outputSize initial)
  outputCursor : current.regs.r11 = outputBase initial + BitVec.ofNat 64 produced.size
  outputPrefix : ∀ index (inside : index < produced.size),
    current.mem.read (outputBase initial + BitVec.ofNat 64 index) = (produced[index]'inside).toBitVec
  outside : CellsUnchangedOutsideOutput initial current
  stack : current.regs.rsp = initial.regs.rsp
  initialized : InitializedOutput initial current produced.size

end Snappy.UncompressBlock.X86_64
