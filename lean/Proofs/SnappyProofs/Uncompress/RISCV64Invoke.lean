import SnappyProofs.Uncompress.RISCV64Setup
import SnappyProofs.GetUncompressedLength.RISCV64Invoke

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (CallState Region AccessGrants WritableFetchGrants containsOffset separatedPoint seeded)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containsSubregion)

private theorem permSplit (m : Memory) (check : Option Arm64.Perm → Bool) (base : Addr) (first next : Nat) :
    m.allPerm check base (first + next) =
      (m.allPerm check base first && m.allPerm check (base + BitVec.ofNat 64 first) next) := by
  induction first generalizing base with
  | zero => simp [Arm64.Memory.allPerm]
  | succ skip ih =>
    have shift : base + BitVec.ofNat 64 (skip + 1) = base + 1#64 + BitVec.ofNat 64 skip := by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 skip) 1#64]
    rw [Nat.succ_add, Arm64.Memory.allPerm, ih, shift]
    simp [Arm64.Memory.allPerm, Bool.and_assoc]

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

theorem scanPerm {m : Memory} {check : Option Arm64.Perm → Bool} {base : Addr} (skip n remaining : Nat)
    (whole : m.allPerm check base (skip + (n + remaining)) = true) :
    m.allPerm check (base + BitVec.ofNat 64 skip) n = true := by
  rw [permSplit m check base skip (n + remaining),
    permSplit m check (base + BitVec.ofNat 64 skip) n remaining] at whole
  simp only [Bool.and_eq_true] at whole
  exact whole.2.1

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

def readerInvocation {start : Invocation} (cursor : Cursor start) : CallState :=
  ⟨⟨(readerBase start.place.code), ⟨start.place.stackAt 80, 16⟩, start.place.input,
    ⟨start.place.stackAt 96, 16⟩, start.place.bytes⟩, cursor.machine, cursor.cpu, cursor.memory⟩

theorem readerRegisters (start : Invocation) :
    (beforeReaderCPU start).pc = (readerBase start.place.code) ∧
    (beforeReaderCPU start).reg 10#5 = start.place.stackAt 80 ∧
    (beforeReaderCPU start).reg 11#5 = start.place.stackAt 96 ∧
    (beforeReaderCPU start).reg 2#5 = start.place.stack.base ∧
    (beforeReaderCPU start).reg 1#5 = start.place.code + 44#64 ∧
    (beforeReaderCPU start).reg 9#5 = start.place.output := by
  simp (config := { decide := true }) [beforeReaderCPU, resultCPU, spanCPU, countCPU, payloadCPU,
    loadOffsetCPU, saveOutputCPU, frameCPU, CPU.reg, CPU.advance, CPU.put]

private theorem disjointSubregion {outer inner other : Region} (enclosed : outer.contains inner.base inner.size)
    (apart : outer.disjoint other) : inner.disjoint other := by
  unfold Region.disjoint at apart ⊢
  unfold Region.contains at enclosed
  rcases apart with noneOuter | noneOther | low | high
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl noneOther)
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem validSubregion {outer inner : Region} (parent : outer.valid) (enclosed : outer.contains inner.base inner.size) :
    inner.valid := by
  unfold Region.valid at parent ⊢
  unfold Region.contains at enclosed
  omega

theorem readerBytes {start : Invocation} (entry : Entry start) (cursor : Cursor start) {i b}
    (item : Snappy.ReadLength.Image.riscv64Instructions.flatten[i]? = some b) :
    cursor.memory.read8 ((readerBase start.place.code) + BitVec.ofNat 64 i) = b.toBitVec := by
  have fit := (List.getElem?_eq_some_iff.mp item).1
  change i < 74 at fit
  rw [← entry.readerImage i b item]
  have inside := containsOffset entry.geometry.reader (offset := i) (width := 1) (by change i + 1 ≤ 76; omega) (by decide)
  have stable := cursorExecutable entry cursor _ (Or.inr (Or.inl inside))
  change cursor.memory.cells ((readerBase start.place.code) + BitVec.ofNat 64 i) =
    start.memory.cells ((readerBase start.place.code) + BitVec.ofNat 64 i) at stable
  simp only [Arm64.Memory.read8, stable]

theorem payloadByte {start : Invocation} (entry : Entry start) (cursor : Cursor start) {i b}
    (item : start.place.bytes[i]? = some b) :
    cursor.memory.read8 (start.place.input.base + BitVec.ofNat 64 i) = b.toBitVec := by
  have fit := (List.getElem?_eq_some_iff.mp item).1
  rw [← entry.data i b item]
  have inside := containsOffset (entry.inputValid) (offset := i) (width := 1)
    (by have extent := entry.inputSize; omega) (by decide)
  have stable := cursor.cells _ (regionReadonly entry (by simp) inside)
  simp only [Arm64.Memory.read8, stable]

theorem slotAlignment {start : Invocation} (entry : Entry start) {offset : Nat} (inside : offset < 112)
    (aligned : offset % 8 = 0) : (start.place.stackAt offset).toNat % 8 = 0 := by
  rw [Placement.stackAt, byteOffsetNat (entry.stackValid) (by rwa [entry.stackSize]), Nat.add_mod, aligned]
  have stack := entry.stackAlign
  omega

theorem readerEntry {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (view : cursor.cpu = beforeReaderCPU start) (mem : cursor.memory = beforeReaderMemory start) :
    Snappy.ReadLength.RISCV64.Entry (readerInvocation cursor) := by
  obtain ⟨pc, desc, output, sp, ret, _⟩ := readerRegisters start
  rw [← view] at pc desc output sp ret
  have stacks := entry.stackValid
  have spanRoom := stackWithin entry (offset := 80) (width := 16) (by decide) (by decide)
  have resultRoom := stackWithin entry (offset := 96) (width := 16) (by decide) (by decide)
  have lengthWord := (localSpanWords start).2.1
  refine
    { codeValid := entry.geometry.reader
      descriptorValid := validSubregion stacks spanRoom
      inputValid := entry.inputValid
      outputValid := validSubregion stacks resultRoom
      descriptorSize := Nat.le_refl 16
      inputSize := Nat.le_of_eq entry.inputSize
      outputSize := Nat.le_refl 16
      codeAlign := ?_
      descriptorAlign := slotAlignment entry (offset := 80) (by decide) (by decide)
      outputAlign := slotAlignment entry (offset := 96) (by decide) (by decide)
      stackAlign := by change (cursor.cpu.reg 2#5).toNat % 16 = 0; rw [sp]; exact entry.stackAlign
      returnAlign := ?_
      returnOutside := ?_
      codeGrant := (cursor.permissions.2.2 _ _).trans entry.readerExec
      outputGrant := ?_
      outputSeparateCode := disjointSubregion resultRoom (entry.stackSeparate (readerCode start.place.code) (by simp))
      outputSeparateDescriptor := ?_
      outputSeparateInput := disjointSubregion resultRoom (entry.stackSeparate start.place.input (by simp))
      registers := cursor.registers
      ram := cursor.ram
      machineProfile := cursorBare entry cursor
      isa := (cursorProfile entry cursor).misaValue
      mseccfg := (cursorProfile entry cursor).security
      protection := fun _ _ item => readerBytes entry cursor item
      pc := pc
      descriptor := desc
      output := output
      input := by change cursor.memory.read64 (start.place.stackAt 80) = _; rw [mem]; exact (localSpanWords start).1
      count := ?_
      descriptorGrant := cursor.permissions.1 _ _ (readWindow 80 16 16 entry.stackRead)
      inputGrant := ?_ }
  · have baseEven : start.place.code.toNat % 2 = 0 := by have := entry.codeAlign; omega
    change (start.place.code - 1920#64).toNat % 2 = 0
    rw [BitVec.sub_eq_add_neg]
    rw [BitVec.toNat_add]
    change ((start.place.code.toNat + (-1920#64 : Addr).toNat) % (2 ^ 64)) % 2 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, baseEven,
      show (-1920#64 : Addr).toNat % 2 = 0 by decide]
  · change (cursor.cpu.reg 1#5).toNat % 2 = 0
    rw [ret]
    have numeric := byteOffsetNat entry.geometry.wrapper (offset := 44) (by change 44 < 140; decide)
    change (start.place.code + 44#64).toNat = start.place.code.toNat + 44 at numeric
    rw [numeric]
    have base := entry.codeAlign
    omega
  · change ¬(readerCode start.place.code).contains (cursor.cpu.reg 1#5) 1
    rw [ret]
    intro inside
    exact separatedPoint entry.geometry.wrapReader (containsOffset entry.geometry.wrapper (offset := 44) (width := 1)
      (by change 44 + 1 ≤ 140; decide) (by decide)) inside
  · change cursor.memory.canWrite (start.place.stackAt 96) 16 = true
    rw [cursor.permissions.2.1]
    exact scanPerm (check := fun p => p.w && !p.x) 96 16 0 entry.stackWrite
  · unfold Region.disjoint
    change 16 = 0 ∨ 16 = 0 ∨ (start.place.stackAt 96).toNat + 16 ≤ (start.place.stackAt 80).toNat ∨
      (start.place.stackAt 80).toNat + 16 ≤ (start.place.stackAt 96).toNat
    rw [Placement.stackAt, Placement.stackAt, byteOffsetNat stacks (offset := 96) (by rw [entry.stackSize]; decide),
      byteOffsetNat stacks (offset := 80) (by rw [entry.stackSize]; decide)]
    exact Or.inr (Or.inr (Or.inr (by omega)))
  · change (cursor.memory.read64 (start.place.stackAt 80 + 8#64)).toNat = start.place.bytes.length
    rw [mem, stackAt_add start.place 80 8, lengthWord]
    exact entry.count
  · intro i b item
    have inBytes : i < start.place.bytes.length := (List.getElem?_eq_some_iff.mp item).1
    have inside := containsOffset (entry.inputValid) (offset := i) (width := 1)
      (by have extent := entry.inputSize; omega) (by decide)
    exact ⟨(entry.grants.read cursor.machine cursor.memory _ 1 cursor.system cursor.permissions (Or.inr (Or.inl inside))
      (Or.inl rfl)).accessible, payloadByte entry cursor item⟩

theorem readerGrants {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (view : cursor.cpu = beforeReaderCPU start) : AccessGrants (readerInvocation cursor) := by
  have descriptor := (readerRegisters start).2.1
  rw [← view] at descriptor
  have lengthPointer : cursor.cpu.reg 10#5 + 8#64 = start.place.stackAt 88 := by
    rw [descriptor, stackAt_add start.place 80 8]
  let pointer := cursor.memory.read64 (cursor.cpu.reg 10#5)
  let afterPair := Snappy.ReadLength.RISCV64.afterWrite cursor.machine cursor.cpu 2 12 pointer
  let afterView := Snappy.ReadLength.RISCV64.afterWriteView cursor.cpu 2 12 pointer
  refine { start := ?_, count := ?_, bytes := ?_, output := ?_, outputCount := ?_ }
  · change Snappy.ReadLength.RISCV64.ReadGrant cursor.memory (seeded cursor.machine cursor.cpu 2) (cursor.cpu.reg 10#5) 8
    rw [descriptor]
    exact entry.grants.read _ _ _ 8 (cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine _))
      cursor.permissions (Or.inr (Or.inr (Or.inl (stackWithin entry (offset := 80) (by decide) (by decide)))))
      (Or.inr ⟨rfl, slotAlignment entry (offset := 80) (by decide) (by decide)⟩)
  · change Snappy.ReadLength.RISCV64.ReadGrant cursor.memory (seeded afterPair afterView 2) (cursor.cpu.reg 10#5 + 8#64) 8
    rw [lengthPointer]
    have pairStable := Snappy.ReadLength.RISCV64.afterWrite_system cursor.machine cursor.cpu 2 12 pointer
    have stable : SystemRegistersAgree start.machine (seeded afterPair afterView 2) :=
      (cursor.system.trans pairStable).trans (SystemRegistersAgree.setNextPC afterPair (afterView.pc + 2#64))
    exact entry.grants.read _ _ _ 8 stable cursor.permissions
      (Or.inr (Or.inr (Or.inl (stackWithin entry (offset := 88) (by decide) (by decide)))))
      (Or.inr ⟨rfl, slotAlignment entry (offset := 88) (by decide) (by decide)⟩)
  · intro state _ shared i small
    change i < start.place.bytes.length at small
    exact entry.grants.read state cursor.memory _ 1 (cursor.system.trans shared) cursor.permissions
      (Or.inr (Or.inl (containsOffset (entry.inputValid) (by have := entry.inputSize; omega)
        (by decide)))) (Or.inl rfl)
  · intro state shared
    exact entry.grants.write state cursor.memory _ 8 (cursor.system.trans shared) cursor.permissions
      (Or.inl (stackWithin entry (offset := 96) (by decide) (by decide)))
      (Or.inr ⟨rfl, slotAlignment entry (offset := 96) (by decide) (by decide)⟩)
  · intro state value shared
    change Snappy.ReadLength.RISCV64.WriteGrant
      (cursor.memory.write64 (start.place.stackAt 96) value) state (start.place.stackAt 96 + 8#64) 8
    rw [stackAt_add start.place 96 8]
    exact entry.grants.write state _ _ 8 (cursor.system.trans shared) (cursor.permissions.write64 _ _)
      (Or.inl (stackWithin entry (offset := 104) (by decide) (by decide)))
      (Or.inr ⟨rfl, slotAlignment entry (offset := 104) (by decide) (by decide)⟩)

theorem readerPermissions {start : Invocation} (entry : Entry start) (cursor : Cursor start) :
    WritableFetchGrants (readerInvocation cursor) := by
  intro memory state cells ram shared offset limit
  apply entry.grants.reader state memory offset (cursor.system.trans shared) _ ram limit
  intro address inside
  exact (cells address inside).trans (cursorExecutable entry cursor address (Or.inr (Or.inl inside)))

theorem callEntryReady {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (view : cursor.cpu = beforeReaderCPU start) (memory : cursor.memory = beforeReaderMemory start) :
    Snappy.ReadLength.RISCV64.callEntry (readerInvocation cursor) := by
  have ret := (readerRegisters start).2.2.2.2.1
  rw [← view] at ret
  refine ⟨readerEntry entry cursor view memory, readerGrants entry cursor view, readerPermissions entry cursor, ?_, ?_⟩
  · change cursor.memory.canExec (cursor.cpu.reg 1#5) 2 = true
    rw [ret, cursor.permissions.2.2]
    exact scanPerm (check := (·.x)) 44 2 94 entry.wrapperExec
  · intro i small overlap
    change (⟨start.place.stackAt 96, 16⟩ : Region).contains (cursor.cpu.reg 1#5 + BitVec.ofNat 64 i) 1 at overlap
    rw [ret, BitVec.add_assoc, ← BitVec.ofNat_add] at overlap
    have inCode := containsOffset entry.geometry.wrapper (offset := 44 + i) (width := 1)
      (by change 44 + i + 1 ≤ 140; omega) (by decide)
    have inStack := containsSubregion (stackWithin entry (offset := 96) (width := 16) (by decide) (by decide)) overlap
    exact separatedPoint (entry.stackSeparate (wrapperCode start.place.code) (by simp)) inStack inCode

end Snappy.Uncompress.RISCV64
