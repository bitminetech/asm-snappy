import SnappyProofs.FrameUncompress.ARM64ReaderSetup
import SnappyProofs.FrameUncompress.ARM64EntryPrefix

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region CallState containsOffset)
open Snappy.GetUncompressedLength.ARM64 (savePair)

set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

private def frameOf (s : State) : Region := ⟨s.sp, 144⟩
private def spanOf (s : State) : Region := ⟨s.sp + 96#64, 16⟩
private def resultOf (s : State) : Region := ⟨s.sp + 112#64, 16⟩
private def inputOf (s : State) (bytes : List UInt8) : Region := ⟨s.readReg64 .x12, bytes.length⟩

def readerInvocation (base : Addr) (s : State) (bytes : List UInt8) : CallState :=
  ⟨⟨readerBase base, spanOf s, inputOf s bytes, resultOf s, bytes⟩, readerState base s⟩

structure ReaderGrants (base : Addr) (s : State) (bytes : List UInt8) : Prop where
  code : (⟨readerBase base, 96⟩ : Region).valid
  stack : (frameOf s).valid
  input : (inputOf s bytes).valid
  codeImage : Snappy.ReadLength.ARM64.HasImage (readerBase base) s.mem
  stackCodeSeparate : (frameOf s).disjoint ⟨readerBase base, 96⟩
  stackInputSeparate : (frameOf s).disjoint (inputOf s bytes)
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : ReadGrant s.mem (frameOf s)
  stackWrite : WriteGrant s.mem (frameOf s)
  count : (s.readReg64 .x14).toNat = bytes.length
  payload : ∀ i b, bytes[i]? = some b →
    s.mem.canRead ((inputOf s bytes).base + BitVec.ofNat 64 i) 1 = true ∧
      s.mem.read8 ((inputOf s bytes).base + BitVec.ofNat 64 i) = b.toBitVec

private theorem stackOffsetNat {s : State} (valid : (frameOf s).valid) {i : Nat} (bounded : i < 144) :
    (s.sp + BitVec.ofNat 64 i).toNat = s.sp.toNat + i := by
  have extent : s.sp.toNat + 144 ≤ 2 ^ 64 := valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

private theorem stackHas {s : State} (valid : (frameOf s).valid) {i n : Nat}
    (inside : i + n ≤ 144) (positive : 0 < n) :
    (frameOf s).contains ⟨s.sp + BitVec.ofNat 64 i, n⟩ :=
  containsOffset valid inside positive

private theorem readerMemory (base : Addr) (s : State) :
    (readerState base s).mem =
      (s.mem.write64 (s.sp + 96#64) (s.readReg64 .x12)).write64 (s.sp + 104#64) (s.readReg64 .x14) := by
  simp [readerState, readerArguments, readerResultArg, readerInputArg, localSpan, savePair, State.setPC,
    State.writeReg64, State.setMem, State.advancePC, BitVec.add_assoc]

private theorem readerOutsideCells {base : Addr} {s : State} (valid : (frameOf s).valid) {a : Addr}
    (outside : ¬(frameOf s).contains ⟨a, 1⟩) :
    (readerState base s).mem.cells a = s.mem.cells a := by
  rw [readerMemory]
  have outsideWrite (i : Nat) (room : i + 8 ≤ 144) (memory : Memory) (value : Addr) :
      (memory.write64 (s.sp + BitVec.ofNat 64 i) value).cells a = memory.cells a := by
    apply write64_cells_outside
    intro lane small equal
    have inside := stackHas valid (i := i + lane) (n := 1) (by omega) (by decide)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inside
    exact outside (equal.symm ▸ inside)
  rw [outsideWrite 104 (by decide), outsideWrite 96 (by decide)]

theorem frameReaderEntry {base : Addr} {s : State} {bytes : List UInt8}
    (running : s.status = .Running) (grants : ReaderGrants base s bytes) :
    Snappy.ReadLength.ARM64.callEntry (readerInvocation base s bytes) := by
  obtain ⟨a0, a1, ret, source, count⟩ := readerArgumentsWords base s
  have spanNat : (spanOf s).base.toNat = s.sp.toNat + 96 := stackOffsetNat grants.stack (by decide)
  have resultNat : (resultOf s).base.toNat = s.sp.toNat + 112 := stackOffsetNat grants.stack (by decide)
  have frame : s.sp.toNat + 144 ≤ 2 ^ 64 := grants.stack
  have spanValid : (spanOf s).valid := by unfold Region.valid; rw [spanNat]; change _ + 16 ≤ _; omega
  have resultValid : (resultOf s).valid := by unfold Region.valid; rw [resultNat]; change _ + 16 ≤ _; omega
  have outOf (other : Region) (apart : (frameOf s).disjoint other) : (resultOf s).disjoint other := by
    unfold Region.disjoint at apart ⊢
    change 144 = 0 ∨ other.size = 0 ∨ s.sp.toNat + 144 ≤ other.base.toNat ∨
      other.base.toNat + other.size ≤ s.sp.toNat at apart
    rw [resultNat]
    change 16 = 0 ∨ other.size = 0 ∨ s.sp.toNat + 112 + 16 ≤ other.base.toNat ∨
      other.base.toNat + other.size ≤ s.sp.toNat + 112
    rcases apart with empty | empty | before | after
    · omega
    · exact Or.inr (Or.inl empty)
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  have stackAligned := grants.stackAligned
  have spanAlign : (spanOf s).base.toNat % 8 = 0 := by rw [spanNat]; omega
  have resultAlign : (resultOf s).base.toNat % 8 = 0 := by rw [resultNat]; omega
  have spanApart : (resultOf s).disjoint (spanOf s) := by
    unfold Region.disjoint
    rw [spanNat, resultNat]
    exact Or.inr (Or.inr (Or.inr (Nat.le_refl _)))
  have outside : Snappy.ReadLength.ARM64.Outside (readerBase base) ((readerState base s).readReg64 .lr) := by
    rw [ret]
    intro site same
    have distinct : ∀ site : Fin Snappy.ReadLength.Image.arm64Words.length,
        300#64 ≠ (-2608 : Addr) + BitVec.ofNat 64 (4 * site.val) := by decide +kernel
    exact distinct site ((BitVec.add_right_inj base).mp
      (by simpa only [readerBase, BitVec.sub_eq_add_neg, BitVec.add_assoc] using same))
  have stableCode : Snappy.ReadLength.ARM64.HasImage (readerBase base) (readerState base s).mem := by
    intro site
    obtain ⟨aligned, exec, word⟩ := grants.codeImage site
    refine ⟨aligned, ?_, ?_⟩
    · rw [readerMemory, write64_canExec, write64_canExec]
      exact exec
    · refine (read32_eq_of_cells _ _ _ ?_).trans word
      intro lane inside
      have bound := site.isLt
      change site.val < 24 at bound
      have code := containsOffset grants.code (i := 4 * site.val + lane) (width := 1)
        (by change 4 * site.val + lane + 1 ≤ 96; omega) (by decide)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at code
      exact readerOutsideCells grants.stack (fun overlap => regionPointDisjoint grants.stackCodeSeparate overlap code)
  have word104 : s.sp + 96#64 + 8#64 = s.sp + 104#64 := by rw [BitVec.add_assoc]; rfl
  have word120 : s.sp + 112#64 + 8#64 = s.sp + 120#64 := by rw [BitVec.add_assoc]; rfl
  have countFromMemory : ((readerState base s).mem.read64 (s.sp + 96#64 + 8#64)).toNat = bytes.length := by
    rw [word104]
    have numeric := congrArg (fun value : Addr => value.toNat) count
    exact numeric.trans grants.count
  have localReads {destination : Addr} (readable : s.mem.canRead destination 8 = true) :
      (readerState base s).mem.canRead destination 8 = true := by
    rw [readerMemory]
    apply write64_keeps_readable
    apply write64_keeps_readable
    exact readable
  have firstRead : (readerState base s).mem.canRead (s.sp + 96#64) 8 = true :=
    localReads (grants.stackRead _ _ (by decide) (stackHas grants.stack (i := 96) (by decide) (by decide)))
  have secondRead : (readerState base s).mem.canRead (s.sp + 96#64 + 8#64) 8 = true := by
    rw [word104]
    exact localReads (grants.stackRead _ _ (by decide) (stackHas grants.stack (i := 104) (by decide) (by decide)))
  have localWrites {destination : Addr} (writable : s.mem.canWrite destination 8 = true) :
      (readerState base s).mem.canWrite destination 8 = true := by
    rw [readerMemory, write64_canWrite, write64_canWrite]
    exact writable
  have firstWrite : (readerState base s).mem.canWrite (s.sp + 112#64) 8 = true :=
    localWrites (grants.stackWrite _ _ (by decide) (stackHas grants.stack (i := 112) (by decide) (by decide)))
  have secondWrite : (readerState base s).mem.canWrite (s.sp + 112#64 + 8#64) 8 = true := by
    rw [word120]
    exact localWrites (grants.stackWrite _ _ (by decide) (stackHas grants.stack (i := 120) (by decide) (by decide)))
  have livePayload : ∀ i byte, bytes[i]? = some byte →
      (readerState base s).mem.canRead ((inputOf s bytes).base + BitVec.ofNat 64 i) 1 = true ∧
        (readerState base s).mem.read8 ((inputOf s bytes).base + BitVec.ofNat 64 i) = byte.toBitVec := by
    intro i byte present
    have fit := (List.getElem?_eq_some_iff.mp present).1
    have own := containsOffset grants.input (i := i) (width := 1) (by change i + 1 ≤ bytes.length; omega) (by decide)
    have spot := grants.payload i byte present
    refine ⟨?_, ?_⟩
    · rw [readerMemory]
      apply write64_keeps_readable
      apply write64_keeps_readable
      exact spot.1
    · rw [← spot.2]
      simp only [Memory.read8, readerOutsideCells grants.stack (fun overlap =>
        regionPointDisjoint grants.stackInputSeparate overlap own)]
  exact ⟨grants.code, spanValid, grants.input, resultValid, Nat.le_refl 16, Nat.le_refl _, Nat.le_refl 16,
    outOf _ grants.stackCodeSeparate, spanApart, outOf _ grants.stackInputSeparate, spanAlign, resultAlign,
    stackAligned, rfl, running, outside, stableCode, a0, a1, source, countFromMemory,
    firstRead, secondRead, firstWrite, secondWrite, livePayload⟩

end Snappy.FrameUncompress.ARM64
