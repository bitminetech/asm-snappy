import SnappyProofs.FrameUncompress.ARM64Return
import SnappyProofs.FrameUncompress.ARM64Expected

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (StackSaved stackBase stackRegisters stackStores prelude_saved
  prelude_stack_stores epilogue epilogue_registers)

set_option maxRecDepth 22000
set_option maxHeartbeats 5500000

/-- The saved-word layout matches the 128-byte wrapper's first 96 bytes.
Shift the entry stack pointer by the extra 16-byte region here. -/
private def adjustedEntry (s : State) : State := s.writeReg64 .sp (s.sp - 16#64)

private theorem adjustedBase (s : State) : stackBase (adjustedEntry s) = frameBase s := by
  change s.sp - 16#64 - 128#64 = s.sp - 144#64
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

def Saved (original : State) (mem : Memory) : Prop := StackSaved (adjustedEntry original) mem

theorem prologueSaved (s : State) : Saved s (prologue s).mem := by
  have proof := prelude_saved (adjustedEntry s)
  rw [prelude_stack_stores, adjustedBase] at proof
  have stack : stackStores (adjustedEntry s) = stackStores s := rfl
  rw [stack] at proof
  rw [prologue_memory]
  exact proof

private theorem adjustedReg (s : State) (r : Reg) (notSP : r ≠ .sp) :
    (adjustedEntry s).readReg64 r = s.readReg64 r := by
  cases r <;> first | rfl | contradiction

theorem Saved.keeps {original : State} {old new : Memory} (saved : Saved original old)
    (same : ∀ i < 96, new.cells (frameBase original + BitVec.ofNat 64 i) =
      old.cells (frameBase original + BitVec.ofNat 64 i)) : Saved original new := by
  intro index
  have originalWord := saved index
  have valid : index.val < 12 := index.isLt
  rw [adjustedBase] at originalWord ⊢
  apply Eq.trans _ originalWord
  apply SnappyProofs.ARM64Memory.read64_eq_of_cells
  intro i within
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same (8 * index.val + i) (by omega)

private theorem returnedReg (s : State) (r : Reg) (notSP : r ≠ .sp) :
    (returned s).readReg64 r = (epilogue s).readReg64 r := by
  cases r <;> first | rfl | contradiction

private theorem savedGPR : ∀ n : BitVec 5, 19 ≤ n.toNat → n.toNat ≤ 29 →
    ∃ i : Fin stackRegisters.length, stackRegisters[i] = .gpr n := by decide +kernel

theorem returnedRegisters {entry body : State} (atFrame : body.sp = frameBase entry)
    (saved : Saved entry body.mem) :
    (returned body).readReg64 .lr = entry.readReg64 .lr ∧
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → (returned body).regs.regs i = entry.regs.regs i) := by
  have frame : body.sp = stackBase (adjustedEntry entry) := atFrame.trans (adjustedBase entry).symm
  have recovered := epilogue_registers frame saved
  constructor
  · have link := recovered ⟨1, by decide⟩
    change (epilogue body).readReg64 .lr = (adjustedEntry entry).readReg64 .lr at link
    exact (returnedReg body .lr (by decide)).trans (link.trans (adjustedReg entry .lr (by decide)))
  · intro i low high
    obtain ⟨index, slot⟩ := savedGPR i low high
    have value := recovered index
    rw [slot] at value
    have before : Reg.gpr i ≠ .sp := by intro impossible; cases impossible
    have eq := (returnedReg body (.gpr i) before).trans (value.trans (adjustedReg entry (.gpr i) before))
    have valid : i ≠ 31#5 := by intro impossible; subst i; contradiction
    simpa [State.readReg64, RegFile.read, valid] using eq

end Snappy.FrameUncompress.ARM64
