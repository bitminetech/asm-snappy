import SnappyProofs.GetUncompressedLength.ARM64

namespace Snappy.GetUncompressedLength.ARM64

open Arm64
open SnappyProofs.ARM64Memory

/-- Layout of the twelve preserved words in the low 96 bytes of the frame. -/
def stackRegisters : List Reg :=
  [.x29, .lr, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28]

def stackStores (entry : State) : List (Nat × Addr) :=
  stackRegisters.zipIdx |>.map (fun (r, index) => (8 * index, entry.readReg64 r))

def storeStack (base : Addr) (memory : Memory) (slots : List (Nat × Addr)) : Memory :=
  slots.foldl (fun m (offset, word) => m.write64 (base + BitVec.ofNat 64 offset) word) memory

theorem storeStack_append (base : Addr) (memory : Memory) (left right : List (Nat × Addr)) :
    storeStack base memory (left ++ right) = storeStack base (storeStack base memory left) right := by
  simp only [storeStack, List.foldl_append]

set_option maxHeartbeats 3500000 in
/-- The fetched prologue writes the caller's register image in ABI slot order. -/
theorem prelude_stack_stores (s : State) :
    (prelude s).mem = storeStack (stackBase s) s.mem (stackStores s) := by
  simp [prelude, savePreserved, saveSites, SaveSite.save, frameState, reservedState, savePair,
    stackRegisters, stackStores, storeStack, State.setMem, State.advancePC, State.writeReg64,
    State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]

/-- Only the selected slot can change an aligned word projection. -/
theorem stored_stack_word (base : Addr) (m : Memory) (slots : List (Nat × Addr))
    (offset : Nat) (valid : offset < 128) (aligned : offset % 8 = 0)
    (within : ∀ row ∈ slots, row.1 < 128 ∧ row.1 % 8 = 0) :
    (storeStack base m slots).read64 (base + BitVec.ofNat 64 offset) =
      slots.foldl (fun word (pos, value) => if offset = pos then value else word)
        (m.read64 (base + BitVec.ofNat 64 offset)) := by
  induction slots generalizing m with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨pos, value⟩ := row
    have cell := within (pos, value) List.mem_cons_self
    have more := fun row member => within row (List.mem_cons_of_mem (pos, value) member)
    have folded := ih (m.write64 (base + BitVec.ofNat 64 pos) value) more
    rw [write64_read64_slot _ _ _ _ _ valid cell.1 aligned cell.2] at folded
    exact folded

theorem stored_stack_cells_outside (base : Addr) (m : Memory) (slots : List (Nat × Addr))
    (addr : Addr) (separate : ∀ row ∈ slots, ∀ i < 8,
      addr ≠ (base + BitVec.ofNat 64 row.1) + BitVec.ofNat 64 i) :
    (storeStack base m slots).cells addr = m.cells addr := by
  induction slots generalizing m with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨pos, word⟩ := row
    have head := separate (pos, word) List.mem_cons_self
    have tail := fun row member => separate row (List.mem_cons_of_mem (pos, word) member)
    exact (ih (m.write64 (base + BitVec.ofNat 64 pos) word) tail).trans
      (write64_cells_outside _ _ _ _ head)

theorem storeStack_permissions (base : Addr) (m : Memory) (slots : List (Nat × Addr)) (addr : Addr) :
    (storeStack base m slots).perm addr = m.perm addr := by
  induction slots generalizing m with
  | nil => rfl
  | cons row rest ih =>
    exact (ih (m.write64 (base + BitVec.ofNat 64 row.1) row.2)).trans (write64_perm _ _ _ _)

theorem storeStack_canWrite (base : Addr) (m : Memory) (slots : List (Nat × Addr)) (addr : Addr) (n : Nat) :
    (storeStack base m slots).canWrite addr n = m.canWrite addr n :=
  allPerm_eq (storeStack_permissions base m slots) _ _ _

theorem storeStack_canExec (base : Addr) (m : Memory) (slots : List (Nat × Addr)) (addr : Addr) (n : Nat) :
    (storeStack base m slots).canExec addr n = m.canExec addr n :=
  allPerm_eq (storeStack_permissions base m slots) _ _ _

theorem storeStack_stillReadable (base : Addr) (m : Memory) (slots : List (Nat × Addr))
    (addr : Addr) (n : Nat) (readable : m.canRead addr n = true) :
    (storeStack base m slots).canRead addr n = true := by
  induction slots generalizing m with
  | nil => exact readable
  | cons row rest ih =>
    exact ih _ (write64_keeps_readable m (base + BitVec.ofNat 64 row.1) row.2 addr n readable)

def StackSaved (entry : State) (memory : Memory) : Prop :=
  ∀ index : Fin stackRegisters.length,
    memory.read64 (stackBase entry + BitVec.ofNat 64 (8 * index.val)) =
      entry.readReg64 stackRegisters[index]

theorem stackStores_aligned (s : State) :
    ∀ row ∈ stackStores s, row.1 < 128 ∧ row.1 % 8 = 0 := by
  intro row member
  have all : (stackStores s).all (fun item => decide (item.1 < 128 ∧ item.1 % 8 = 0)) = true := by
    simp [stackStores, stackRegisters, List.zipIdx]
  exact of_decide_eq_true (List.all_eq_true.mp all row member)

set_option maxHeartbeats 3500000 in
theorem prelude_saved (entry : State) : StackSaved entry (prelude entry).mem := by
  intro index
  have limit : index.val < 12 := index.isLt
  rw [prelude_stack_stores, stored_stack_word _ _ _ _ (by omega) (by omega) (stackStores_aligned entry)]
  have select : ∀ (i : Fin stackRegisters.length),
      (stackStores entry).foldl (fun word (pos, value) => if 8 * i.val = pos then value else word)
        (entry.mem.read64 (stackBase entry + BitVec.ofNat 64 (8 * i.val))) =
      entry.readReg64 stackRegisters[i] := by
    intro i
    have bound : i.val < 12 := i.isLt
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩
    | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ => rfl
    | ⟨n + 12, within⟩ =>
      change n + 12 < 12 at within
      omega
  exact select index

theorem StackSaved.writeLocal {entry : State} {m : Memory} (saved : StackSaved entry m)
    (offset : Nat) (above : 96 ≤ offset) (bounded : offset < 128) (aligned : offset % 8 = 0)
    (value : Addr) : StackSaved entry (m.write64 (stackBase entry + BitVec.ofNat 64 offset) value) := by
  intro index
  have indexBound : index.val < 12 := index.isLt
  rw [write64_read64_slot _ _ _ _ _ (by omega) bounded (by omega) aligned,
    ite_eq_right (by omega : 8 * index.val ≠ offset)]
  exact saved index

theorem StackSaved.writeOutput {entry : State} {m : Memory} (saved : StackSaved entry m)
    (dest value : Addr)
    (separate : ∀ offset < 96, ∀ i < 8,
      stackBase entry + BitVec.ofNat 64 offset ≠ dest + BitVec.ofNat 64 i) :
    StackSaved entry (m.write64 dest value) := by
  intro index
  have used : index.val < 12 := index.isLt
  rw [write64_read64_outside]
  · exact saved index
  · intro i hi j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact separate (8 * index.val + i) (by omega) j hj

theorem epilogue_unchanged_fields (s : State) :
    (epilogue s).mem = s.mem ∧ (epilogue s).status = s.status ∧
      (epilogue s).readReg64 .x0 = s.readReg64 .x0 ∧
      (epilogue s).trace = s.trace ∧ (epilogue s).fs = s.fs ∧
      (epilogue s).oracleIdx = s.oracleIdx := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem epilogue_stack {entry body : State} (frame : body.sp = stackBase entry) :
    (epilogue body).sp = entry.sp := by
  change body.sp + 128#64 = entry.sp
  rw [frame, stackBase, BitVec.sub_add_cancel]

theorem epilogue_link {entry body : State} (frame : body.sp = stackBase entry)
    (saved : StackSaved entry body.mem) : (epilogue body).pc = entry.readReg64 .lr := by
  have link := saved ⟨1, by decide⟩
  change body.mem.read64 (stackBase entry + 8#64) = entry.readReg64 .lr at link
  have memory : (restorePreserved body).mem = body.mem := rfl
  have stack : (restorePreserved body).sp = body.sp := rfl
  simpa [epilogue, restoredState, pullPair, State.readReg64, State.writeReg64, State.advancePC,
    State.setPC, RegFile.read, RegFile.write, memory, stack, frame] using link

private def restoredFile (s : State) (i : BitVec 5) : Addr :=
  let load (offset : Addr) := s.mem.read64 (s.sp + offset)
  if i = 30#5 then load 8#64 else if i = 29#5 then load 0#64
  else if i = 20#5 then load 24#64 else if i = 19#5 then load 16#64
  else if i = 22#5 then load 40#64 else if i = 21#5 then load 32#64
  else if i = 24#5 then load 56#64 else if i = 23#5 then load 48#64
  else if i = 26#5 then load 72#64 else if i = 25#5 then load 64#64
  else if i = 28#5 then load 88#64 else if i = 27#5 then load 80#64
  else s.regs.regs i

set_option maxRecDepth 32768 in
private theorem epilogue_file (s : State) (i : BitVec 5) :
    (epilogue s).regs.regs i = restoredFile s i := by
  simp [epilogue, restoredState, restorePreserved, SaveSite.restore, saveSites, pullPair,
    State.readReg64, State.writeReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write,
    restoredFile, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem epilogue_registers {entry body : State} (frame : body.sp = stackBase entry)
    (saved : StackSaved entry body.mem) : ∀ i : Fin stackRegisters.length,
    (epilogue body).readReg64 stackRegisters[i] = entry.readReg64 stackRegisters[i] := by
  intro i
  have bound : i.val < 12 := i.isLt
  have word := saved i
  obtain ⟨pos, fits⟩ := i
  have possibilities : pos = 0 ∨ pos = 1 ∨ pos = 2 ∨ pos = 3 ∨ pos = 4 ∨ pos = 5 ∨
      pos = 6 ∨ pos = 7 ∨ pos = 8 ∨ pos = 9 ∨ pos = 10 ∨ pos = 11 := by
    change pos < 12 at bound
    omega
  rcases possibilities with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (epilogue body).readReg64 .x29 = entry.readReg64 .x29
    change body.mem.read64 (stackBase entry + 0#64) = entry.readReg64 .x29 at word
    simpa [State.readReg64, RegFile.read, epilogue_file, restoredFile, frame] using word
  · change (epilogue body).readReg64 .lr = entry.readReg64 .lr
    change body.mem.read64 (stackBase entry + 8#64) = entry.readReg64 .lr at word
    simpa [State.readReg64, RegFile.read, epilogue_file, restoredFile, frame] using word
  · change (epilogue body).readReg64 .x19 = entry.readReg64 .x19
    change body.mem.read64 (stackBase entry + 16#64) = entry.readReg64 .x19 at word
    simpa [State.readReg64, RegFile.read, epilogue_file, restoredFile, frame] using word
  · change (epilogue body).readReg64 .x20 = entry.readReg64 .x20
    change body.mem.read64 (stackBase entry + 24#64) = entry.readReg64 .x20 at word
    simpa [State.readReg64, RegFile.read, epilogue_file, restoredFile, frame] using word
  · change (epilogue body).readReg64 .x21 = entry.readReg64 .x21
    change body.mem.read64 (stackBase entry + 32#64) = entry.readReg64 .x21 at word
    simpa [State.readReg64, RegFile.read, epilogue_file, restoredFile, frame] using word
  · change (epilogue body).readReg64 .x22 = entry.readReg64 .x22
    change body.mem.read64 (stackBase entry + 40#64) = entry.readReg64 .x22 at word
    simpa [State.readReg64, RegFile.read, epilogue_file, restoredFile, frame] using word
  · change (epilogue body).readReg64 .x23 = entry.readReg64 .x23
    change body.mem.read64 (stackBase entry + 48#64) = entry.readReg64 .x23 at word
    simpa [State.readReg64, RegFile.read, epilogue_file, restoredFile, frame] using word
  · change (epilogue body).readReg64 .x24 = entry.readReg64 .x24
    change body.mem.read64 (stackBase entry + 56#64) = entry.readReg64 .x24 at word
    simpa [State.readReg64, RegFile.read, epilogue_file, restoredFile, frame] using word
  · change (epilogue body).readReg64 .x25 = entry.readReg64 .x25
    change body.mem.read64 (stackBase entry + 64#64) = entry.readReg64 .x25 at word
    simpa [State.readReg64, RegFile.read, epilogue_file, restoredFile, frame] using word
  · change (epilogue body).readReg64 .x26 = entry.readReg64 .x26
    change body.mem.read64 (stackBase entry + 72#64) = entry.readReg64 .x26 at word
    simpa [State.readReg64, RegFile.read, epilogue_file, restoredFile, frame] using word
  · change (epilogue body).readReg64 .x27 = entry.readReg64 .x27
    change body.mem.read64 (stackBase entry + 80#64) = entry.readReg64 .x27 at word
    simpa [State.readReg64, RegFile.read, epilogue_file, restoredFile, frame] using word
  · change (epilogue body).readReg64 .x28 = entry.readReg64 .x28
    change body.mem.read64 (stackBase entry + 88#64) = entry.readReg64 .x28 at word
    simpa [State.readReg64, RegFile.read, epilogue_file, restoredFile, frame] using word

end Snappy.GetUncompressedLength.ARM64
