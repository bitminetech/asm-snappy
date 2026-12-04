import SnappyProofs.FrameUncompress.ARM64Arguments
import SnappyProofs.FrameUncompress.ARM64Entry

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.GetUncompressedLength.ARM64 (SaveSite saveSites stackStores stackStores_aligned storeStack
  stored_stack_cells_outside storeStack_permissions storeStack_stillReadable)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

theorem regionPointDisjoint {left right : Region} {a : Addr}
    (separate : left.disjoint right) (inLeft : left.contains ⟨a, 1⟩) (inRight : right.contains ⟨a, 1⟩) : False := by
  unfold Region.disjoint at separate
  change left.base.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ left.base.toNat + left.size at inLeft
  change right.base.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ right.base.toNat + right.size at inRight
  rcases separate with empty | empty | before | after <;> omega

theorem codeApartFromFrame {s : Invocation} (entry : Entry s) :
    StackCodeSeparate s.code (frameRegion s).base := by
  have separate := entry.writesSeparate (frameRegion s) (by simp [mutableRegions]) (wrapperRegion s) (by simp [codeRegions])
  intro site lane inside offset frameOffset eq
  have size := site.isLt
  change site.val < 144 at size
  have inCode := containsOffset (entry.valid (wrapperRegion s) (by simp [codeRegions]))
    (i := 4 * site.val + lane) (width := 1) (by change 4 * site.val + lane + 1 ≤ 576; omega) (by decide)
  have inStack := frameWindow entry (offset := offset) (n := 1) (by omega) (by decide)
  have same : s.code + BitVec.ofNat 64 (4 * site.val + lane) = (frameRegion s).base + BitVec.ofNat 64 offset := by
    simpa only [address, BitVec.ofNat_add, BitVec.add_assoc] using eq
  exact regionPointDisjoint separate inStack (same ▸ inCode)

private theorem alignedBits (addr : Addr) (aligned : addr.toNat % 16 = 0) : addr &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change addr.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

theorem enterNativeFrame {s : Invocation} (entry : Entry s) :
    WrapperSteps s.code (prologueRows s.cpu) s.cpu (prologue s.cpu) ∧ Loaded s.code (prologue s.cpu).mem := by
  have stackEq : (frameRegion s).base = frameBase s.cpu := by
    change s.stack - 144#64 = s.cpu.sp - 144#64
    rw [entry.initialSP]
  have alignment : s.cpu.spAligned = true := by
    simp [State.spAligned, entry.initialSP, alignedBits s.stack entry.spAligned]
  have frameAligned : (frameBase s.cpu).toNat % 16 = 0 := by
    rw [← stackEq, initialFrameNat entry]
    have orig := entry.spAligned
    have bound := entry.spRoom
    omega
  exact enterFrameRows entry.loaded.wrapper entry.running entry.initialPC alignment (alignedBits _ frameAligned)
    (stackEq ▸ codeApartFromFrame entry) (stackEq ▸ initialFrameWrites entry)

theorem frameStateProjection (s : State) :
    (prologue s).sp = frameBase s ∧ (prologue s).pc = s.pc + 28#64 ∧ (prologue s).status = s.status ∧
      ∀ i : BitVec 5, i ≠ 29#5 → (prologue s).regs.regs i = s.regs.regs i := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · simp [prologue, framed, reserved, saveSites, SaveSite.save, State.setMem, State.advancePC, State.writeReg64,
      BitVec.add_assoc]
  · intro i original
    simp [prologue, framed, reserved, saveSites, SaveSite.save, State.setMem, State.advancePC, State.writeReg64,
      RegFile.write, original]

theorem frameKeepsCells {s : Invocation} (entry : Entry s) {a : Addr}
    (outside : ¬(frameRegion s).contains ⟨a, 1⟩) :
    (prologue s.cpu).mem.cells a = s.cpu.mem.cells a := by
  rw [prologue_memory]
  apply stored_stack_cells_outside
  intro row belongs lane fits equal
  have low : ∀ item ∈ stackStores s.cpu, item.1 < 96 := by
    intro item present
    have bound : (stackStores s.cpu).all (fun item => decide (item.1 < 96)) = true := by
      simp [stackStores, Snappy.GetUncompressedLength.ARM64.stackRegisters, List.zipIdx]
    exact of_decide_eq_true (List.all_eq_true.mp bound item present)
  have stack : frameBase s.cpu = (frameRegion s).base := by
    change s.cpu.sp - 144#64 = s.stack - 144#64
    rw [entry.initialSP]
  have member := frameWindow entry (offset := row.1 + lane) (n := 1) (by have := low row belongs; omega) (by decide)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← stack] at member
  exact outside (equal.symm ▸ member)

theorem frameKeepsRead {s : Invocation} {address : Addr} {width : Nat}
    (allowed : s.cpu.mem.canRead address width = true) :
    (prologue s.cpu).mem.canRead address width = true := by
  rw [prologue_memory]
  exact storeStack_stillReadable _ _ _ _ _ allowed

theorem frameKeepsPermissions (s : Invocation) (address : Addr) :
    (prologue s.cpu).mem.perm address = s.cpu.mem.perm address := by
  rw [prologue_memory]
  exact storeStack_permissions _ _ _ _

end Snappy.FrameUncompress.ARM64
