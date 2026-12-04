import SnappyProofs.FrameUncompress.RISCV64ReaderSetup
import SnappyProofs.FrameUncompress.RISCV64Saved
import SnappyProofs.FrameUncompress.RISCV64HeaderValue
import SnappyProofs.FrameUncompress.RISCV64Scope
import SnappyProofs.Uncompress.RISCV64Invoke

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region separatedPoint containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat)
open Snappy.Uncompress.RISCV64 (scanPerm containedRegionValid disjointEnclosed)

def readerPlacement (p : Placement) (offset count : Nat) : Snappy.ReadLength.RISCV64.Placement :=
  ⟨readerBase p.code, ⟨stackSlot p 10, 16⟩, ⟨p.data + BitVec.ofNat 64 offset, count⟩,
    ⟨stackSlot p 12, 16⟩, (p.bytes.data.toList.drop offset).take count⟩

def readerInvocation {start : Invocation} (cursor : Cursor start) (offset count : Nat) :
    Snappy.ReadLength.RISCV64.CallState :=
  ⟨readerPlacement start.place offset count, cursor.machine, cursor.cpu, cursor.memory⟩

structure ReaderReady (start : Invocation) (cursor : Cursor start) (offset count : Nat) : Prop where
  pc : cursor.cpu.pc = readerBase start.place.code
  ra : cursor.cpu.reg 1 = start.place.code + 268#64
  sp : cursor.cpu.reg 2 = start.place.stack
  input : cursor.cpu.reg 10 = stackSlot start.place 10
  output : cursor.cpu.reg 11 = stackSlot start.place 12
  pointer : cursor.memory.read64 (stackSlot start.place 10) = start.place.data + BitVec.ofNat 64 offset
  length : (cursor.memory.read64 (stackSlot start.place 11)).toNat = count
  range : offset + count ≤ start.place.bytes.size

theorem readerReady {start : Invocation} {before after : Cursor start}
    (setup : ReaderSetup start before after) {offset count : Nat}
    (sp : before.cpu.reg 2 = start.place.stack)
    (payload : before.cpu.reg 7 = start.place.data + BitVec.ofNat 64 offset)
    (length : (before.cpu.reg 30).toNat = count)
    (fits : offset + count ≤ start.place.bytes.size) : ReaderReady start after offset count := by
  refine ⟨setup.pc, setup.ra, (setup.registers 2 (by decide) (by decide) (by decide)).trans sp,
    setup.input, setup.output, ?_, ?_, fits⟩
  · rw [setup.memory, readerSetupMemory, slotPairWord, ite_eq_right (by decide : (10 : Fin 16) ≠ 11),
      slotPairWord, ite_eq_left rfl, payload]
  · rw [setup.memory, readerSetupMemory, slotPairWord, ite_eq_left rfl, length]

theorem readerBodyByte {p : Placement} {off count i : Nat} {b : UInt8}
    (item : (readerPlacement p off count).bytes[i]? = some b) : p.bytes[off + i]? = some b := by
  unfold readerPlacement at item
  dsimp only at item
  rw [List.getElem?_take] at item
  split at item
  · rw [List.getElem?_drop] at item
    change p.bytes.data[off + i]? = some b
    simpa only [Array.getElem?_toList] using item
  · contradiction

theorem readerImageByte {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {i : Nat} {b : UInt8} (image : Snappy.ReadLength.Image.riscv64Instructions.flatten[i]? = some b) :
    cursor.memory.read8 (readerBase start.place.code + BitVec.ofNat 64 i) = b.toBitVec := by
  let r : Region := ⟨readerBase start.place.code, 76⟩
  have member : r ∈ start.place.executable := by simp [r, Placement.executable]
  have size : Snappy.ReadLength.Image.riscv64Instructions.flatten.length = 74 := by decide +kernel
  have h := (List.getElem?_eq_some_iff.mp image).1
  rw [size] at h
  have cover := containsOffset (entryExecutable entry member) (offset := i) (width := 1)
    (by change _ ≤ 76; omega) (by decide)
  have same := borrowedCells entry cursor (List.mem_append_left _ member) cover
  unfold Arm64.Memory.read8
  rw [same]
  exact entry.readerImage i b image

private theorem liveSplit (m : Memory) (base : Addr) (first next : Nat) :
    m.allNoLazyFree base (first + next) =
      (m.allNoLazyFree base first && m.allNoLazyFree (base + BitVec.ofNat 64 first) next) := by
  induction first generalizing base with
  | zero => simp [Arm64.Memory.allNoLazyFree]
  | succ skip ih =>
    have shift : base + BitVec.ofNat 64 (skip + 1) = base + 1#64 + BitVec.ofNat 64 skip := by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 skip) 1#64]
    rw [Nat.succ_add, Arm64.Memory.allNoLazyFree, ih, shift]
    simp [Arm64.Memory.allNoLazyFree, Bool.and_assoc]

private theorem readWindow {m : Memory} {base : Addr} (skip n remaining : Nat)
    (whole : m.canRead base (skip + (n + remaining)) = true) :
    m.canRead (base + BitVec.ofNat 64 skip) n = true := by
  unfold Arm64.Memory.canRead at whole ⊢
  simp only [Bool.and_eq_true] at whole ⊢
  obtain ⟨permission, live⟩ := whole
  rw [liveSplit m base skip (n + remaining),
    liveSplit m (base + BitVec.ofNat 64 skip) n remaining] at live
  simp only [Bool.and_eq_true] at live
  exact ⟨scanPerm skip n remaining permission, live.2.1⟩

private theorem regionSymm {a b : Region} (apart : a.disjoint b) : b.disjoint a := by
  rcases apart with h | h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl h))

set_option maxRecDepth 4096 in
theorem readerLeafEntry {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {offset count : Nat} (ready : ReaderReady start cursor offset count) :
    Snappy.ReadLength.RISCV64.Entry (readerInvocation cursor offset count) := by
  let p := start.place
  let source : Region := ⟨p.data + BitVec.ofNat 64 offset, count⟩
  let executable : Region := ⟨readerBase p.code, 76⟩
  have frameMem : p.frame ∈ p.mutable := by simp [p, Placement.mutable]
  have executableMem : executable ∈ p.executable := by simp [executable, p, Placement.executable]
  have dataMem : p.encoded ∈ p.borrowed := by simp [p, Placement.borrowed]
  have descRoom : p.frame.contains (stackSlot p 10) 16 := stackContained entry (offset := 80) (by decide)
  have resultRoom : p.frame.contains (stackSlot p 12) 16 := stackContained entry (offset := 96) (by decide)
  have sourceRoom := payloadContained entry ready.range
  have frameValid := entryMutable entry frameMem
  have descAlign := (stackRowAddress entry cursor.cpu ready.sp 10).2.2
  have resultAlign := (stackRowAddress entry cursor.cpu ready.sp 12).2.2
  have readerEven : (readerBase p.code).toNat % 2 = 0 := by
    have base : p.code.toNat % 2 = 0 := by have h := entry.codeAlign; change p.code.toNat % 4 = 0 at h; omega
    unfold readerBase
    rw [BitVec.sub_eq_add_neg, BitVec.toNat_add]
    change ((p.code.toNat + (-2576#64 : Addr).toNat) % (2 ^ 64)) % 2 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, base]
    decide
  have returnNat : (p.code + 268#64).toNat = p.code.toNat + 268 :=
    byteOffsetNat (wrapperValid entry) (offset := 268) (by change 268 < 498; decide)
  have descNat : (stackSlot p 10).toNat = p.stack.toNat + 80 :=
    byteOffsetNat frameValid (offset := 80) (by change 80 < 128; decide)
  have resultNat : (stackSlot p 12).toNat = p.stack.toNat + 96 :=
    byteOffsetNat frameValid (offset := 96) (by change 96 < 128; decide)
  have countExact : (readerPlacement p offset count).bytes.length = count := by
    unfold readerPlacement
    dsimp only
    rw [List.length_take, List.length_drop, Array.length_toList, Nat.min_eq_left]
    have := ready.range
    change offset + count ≤ p.bytes.size at this
    exact Nat.le_sub_of_add_le' this
  have frameRead := entry.readable _ (List.mem_append_right _ frameMem)
  have frameWrite := entry.writable _ frameMem
  have exec := entry.executable _ executableMem
  refine
    { codeValid := entryExecutable entry executableMem
      descriptorValid := containedRegionValid descRoom frameValid
      inputValid := containedRegionValid sourceRoom (entry.mapped _ (List.mem_append_left _ (List.mem_append_right _ dataMem)))
      outputValid := containedRegionValid resultRoom frameValid
      descriptorSize := Nat.le_refl 16
      inputSize := Nat.le_of_eq countExact
      outputSize := Nat.le_refl 16
      codeAlign := readerEven
      descriptorAlign := descAlign
      outputAlign := resultAlign
      stackAlign := by change (cursor.cpu.reg 2).toNat % 16 = 0; rw [ready.sp]; exact entry.stackAlign
      returnAlign := ?_
      returnOutside := ?_
      codeGrant := (cursor.grantsStable.2.2 _ _).trans exec
      outputGrant := ?_
      outputSeparateCode := frameSeparateBorrowed entry resultRoom (List.mem_append_left _ executableMem)
      outputSeparateDescriptor := ?_
      outputSeparateInput := ?_
      registers := cursor.registers
      ram := cursor.ram
      machineProfile := cursor.bare entry
      isa := (cursor.profile entry).misaValue
      mseccfg := (cursor.profile entry).security
      protection := fun _ _ image => readerImageByte entry cursor image
      pc := ready.pc
      descriptor := ready.input
      output := ready.output
      input := ready.pointer
      count := ?_
      descriptorGrant := ?_
      inputGrant := ?_ }
  · change (cursor.cpu.reg 1).toNat % 2 = 0
    rw [ready.ra, returnNat]
    have base := entry.codeAlign
    change p.code.toNat % 4 = 0 at base
    omega
  · change ¬executable.contains (cursor.cpu.reg 1) 1
    rw [ready.ra]
    intro inside
    change (readerBase p.code).toNat ≤ (p.code + 268#64).toNat ∧
      (p.code + 268#64).toNat + 1 ≤ (readerBase p.code).toNat + 76 at inside
    rw [returnNat] at inside
    have base : readerBase p.code = p.code + (-2576#64) := by unfold readerBase; bv_omega
    rw [base, BitVec.toNat_add] at inside
    have delta : (-2576#64 : Addr).toNat = 2^64 - 2576 := by decide +kernel
    rw [delta] at inside
    have codeBound := p.code.isLt
    omega
  · change cursor.memory.canWrite (stackSlot p 12) 16 = true
    rw [cursor.grantsStable.2.1]
    exact scanPerm (check := fun q => q.w && !q.x) 96 16 16 frameWrite
  · change (⟨stackSlot p 12, 16⟩ : Region).disjoint ⟨stackSlot p 10, 16⟩
    unfold Region.disjoint
    simp only [descNat, resultNat]
    exact .inr (.inr (.inr (by omega)))
  · have outside := frameSeparateBorrowed entry resultRoom (List.mem_append_right _ dataMem)
    have enclosed : p.encoded.contains source.base source.size := sourceRoom
    exact regionSymm (disjointEnclosed enclosed (regionSymm outside))
  · change (cursor.memory.read64 (stackSlot p 10 + 8#64)).toNat = (readerPlacement p offset count).bytes.length
    rw [slotWordNext _ 10 (by decide), countExact]
    exact ready.length
  · exact cursor.readable _ _ (readWindow 80 16 32 frameRead)
  · intro i b item
    have item' := readerBodyByte item
    have iFits := (List.getElem?_eq_some_iff.mp item).1
    change i < (readerPlacement p offset count).bytes.length at iFits
    rw [countExact] at iFits
    have fits := ready.range
    have pos : offset + i < p.bytes.size := by change offset + count ≤ p.bytes.size at fits; omega
    have a : (p.data + BitVec.ofNat 64 offset) + BitVec.ofNat 64 i = p.data + BitVec.ofNat 64 (offset + i) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    change cursor.memory.canRead ((p.data + BitVec.ofNat 64 offset) + BitVec.ofNat 64 i) 1 = true ∧ _
    rw [a]
    have inArea := payloadContained entry (offset := offset + i) (length := 1) (by exact pos)
    have grant := entry.grants.read cursor.machine cursor.memory _ 1 cursor.system cursor.grantsStable
      ⟨_, List.mem_append_left _ dataMem, inArea⟩ (.inl rfl)
    refine ⟨grant.accessible, ?_⟩
    have eq : p.bytes[offset + i]'pos = b := by
      exact (getElem?_eq_some_iff.mp item').2
    change cursor.memory.read8 ((p.data + BitVec.ofNat 64 offset) + BitVec.ofNat 64 i) = _
    rw [a, sourceByte entry cursor _ pos, eq]

end Snappy.FrameUncompress.RISCV64
