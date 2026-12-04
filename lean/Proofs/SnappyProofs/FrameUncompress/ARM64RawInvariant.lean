import SnappyProofs.FrameUncompress.ARM64RawLoop

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def copyLength (s : State) : Nat := (s.readReg64 .x14).toNat
def copySource (s : State) (offset : Nat) : Addr := s.readReg64 .x12 + BitVec.ofNat 64 offset
def copyDestination (s : State) (offset : Nat) : Addr := s.readReg64 .x9 + BitVec.ofNat 64 offset

/-- The caller's chunk proof supplies nonoverlapping input and output slices
and the grants used by the two transfer widths. -/
structure CopyGrants (code : Addr) (initial : State) : Prop where
  read : ∀ offset wide, offset + transferBytes wide ≤ copyLength initial →
    initial.mem.canRead (copySource initial offset) (transferBytes wide) = true
  write : ∀ offset wide, offset + transferBytes wide ≤ copyLength initial →
    initial.mem.canWrite (copyDestination initial offset) (transferBytes wide) = true
  disjoint : ∀ src < copyLength initial, ∀ dst < copyLength initial,
    copySource initial src ≠ copyDestination initial dst
  executable : ∀ site : Site, ∀ lane < 4, ∀ dst < copyLength initial,
    address code site + BitVec.ofNat 64 lane ≠ copyDestination initial dst

structure CopyProgress (initial current : State) (copied : Nat) : Prop where
  source : current.readReg64 .x12 = copySource initial copied
  destination : current.readReg64 .x9 = copyDestination initial copied
  remaining : copyLength current + copied = copyLength initial
  output : ∀ i < copied, current.mem.read8 (copyDestination initial i) = initial.mem.read8 (copySource initial i)
  outside : ∀ a, (∀ i < copyLength initial, a ≠ copyDestination initial i) → current.mem.cells a = initial.mem.cells a
  readable : ∀ a n, initial.mem.canRead a n = true → current.mem.canRead a n = true
  permissions : ∀ a, current.mem.perm a = initial.mem.perm a
  registers : ∀ i : BitVec 5, i ≠ 9#5 → i ≠ 12#5 → i ≠ 13#5 → i ≠ 14#5 →
    current.regs.regs i = initial.regs.regs i
  sp : current.sp = initial.sp
  status : current.status = initial.status
  vectors : current.vregs = initial.vregs

theorem CopyProgress.initial (s : State) : CopyProgress s s 0 := by
  exact ⟨by simp [copySource], by simp [copyDestination], by simp, by omega, fun _ _ => rfl, fun _ _ h => h, fun _ => rfl,
    fun _ _ _ _ _ => rfl, rfl, rfl, rfl⟩

private theorem cellWindow {left right : Memory} (address : Addr) (n : Nat)
    (same : ∀ i < n, left.cells (address + BitVec.ofNat 64 i) = right.cells (address + BitVec.ofNat 64 i)) :
    left.allNoLazyFree address n = right.allNoLazyFree address n := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih =>
    have first : left.cells address = right.cells address := by simpa using same 0 (by omega)
    have rest : ∀ i < n, left.cells (address + 1#64 + BitVec.ofNat 64 i) =
        right.cells (address + 1#64 + BitVec.ofNat 64 i) := by
      intro i small
      have cell := same (1 + i) (by omega)
      simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using cell
    simp only [Memory.allNoLazyFree, Memory.isLazyFree, first, ih _ rest]

theorem copyAccess {base : Addr} {initial current : State} {done : Nat}
    (entry : CopyGrants base initial) (progress : CopyProgress initial current done)
    (wide : Bool) (fits : transferBytes wide ≤ copyLength current) :
    current.mem.canRead (current.readReg64 .x12) (transferBytes wide) = true ∧
      current.mem.canWrite (current.readReg64 .x9) (transferBytes wide) = true ∧
      (∀ site : Site, ∀ lane < 4, ∀ i < transferBytes wide,
        address base site + BitVec.ofNat 64 lane ≠ current.readReg64 .x9 + BitVec.ofNat 64 i) := by
  have remains := progress.remaining
  have room : done + transferBytes wide ≤ copyLength initial := by omega
  have readNow (i : Nat) (small : i < transferBytes wide) :
      current.mem.cells (current.readReg64 .x12 + BitVec.ofNat 64 i) =
        initial.mem.cells (current.readReg64 .x12 + BitVec.ofNat 64 i) := by
    rw [progress.source, copySource, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply progress.outside
    intro offset inside
    exact entry.disjoint (done + i) (by omega) offset inside
  refine ⟨?_, ?_, ?_⟩
  · unfold Memory.canRead
    rw [allPerm_eq progress.permissions, cellWindow _ _ readNow, progress.source]
    exact entry.read done wide room
  · unfold Memory.canWrite
    rw [allPerm_eq progress.permissions, progress.destination]
    exact entry.write done wide room
  · intro site lane atSite i small
    rw [progress.destination, copyDestination, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.executable site lane atSite (done + i) (by omega)

private theorem addressInject {base : Addr} {i j : Nat} (left : i < 2 ^ 64) (right : j < 2 ^ 64)
    (same : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j) : i = j := by
  have values := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right] using values

theorem copiedProgress {base : Addr} {initial current : State} {done : Nat}
    (entry : CopyGrants base initial) (progress : CopyProgress initial current done)
    (wide : Bool) (fits : transferBytes wide ≤ copyLength current) :
    CopyProgress initial (copiedOnce base wide current) (done + transferBytes wide) := by
  let n := transferBytes wide
  let next := copiedOnce base wide current
  have remains := progress.remaining
  have room : done + n ≤ copyLength initial := by change done + transferBytes wide ≤ copyLength initial; omega
  have absolute : copyLength initial < 2 ^ 64 := (initial.readReg64 .x14).isLt
  have srcShift : ∀ i : Nat, current.readReg64 .x12 + BitVec.ofNat 64 i = copySource initial (done + i) := by
    intro i
    rw [progress.source, copySource, copySource, BitVec.ofNat_add, BitVec.add_assoc]
  have dstShift : ∀ i : Nat, current.readReg64 .x9 + BitVec.ofNat 64 i = copyDestination initial (done + i) := by
    intro i
    rw [progress.destination, copyDestination, copyDestination, BitVec.ofNat_add, BitVec.add_assoc]
  have src : next.readReg64 .x12 = current.readReg64 .x12 + BitVec.ofNat 64 n := by
    simp [next, n, copiedOnce, decremented, writtenTransfer, fetchedTransfer, State.writeReg64, State.advancePC,
      State.setMem, State.setPC, State.readReg64, RegFile.read, RegFile.write]
  have dst : next.readReg64 .x9 = current.readReg64 .x9 + BitVec.ofNat 64 n := by
    simp [next, n, copiedOnce, decremented, writtenTransfer, fetchedTransfer, State.writeReg64, State.advancePC,
      State.setMem, State.setPC, State.readReg64, RegFile.read, RegFile.write]
  have leftCount : next.readReg64 .x14 = current.readReg64 .x14 - BitVec.ofNat 64 n := by
    simp [next, n, copiedOnce, decremented, writtenTransfer, fetchedTransfer, State.writeReg64, State.advancePC,
      State.setMem, State.setPC, State.readReg64, RegFile.read, RegFile.write]
  have width : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have bound : (BitVec.ofNat 64 n).toNat ≤ (current.readReg64 .x14).toNat := by
    rw [width]
    exact fits
  refine ⟨src.trans (srcShift n), dst.trans (dstShift n), ?_, ?_, ?_, ?_, ?_, ?_, progress.sp, progress.status, progress.vectors⟩
  · unfold copyLength
    rw [leftCount, BitVec.toNat_sub_of_le bound, width]
    change copyLength current - n + (done + n) = copyLength initial
    have enough : n ≤ copyLength current := fits
    omega
  · intro i before
    change i < done + n at before
    by_cases previous : i < done
    · have disjoint : ∀ lane < transferBytes wide,
          copyDestination initial i ≠ current.readReg64 .x9 + BitVec.ofNat 64 lane := by
        intro lane laneFits bad
        rw [dstShift, copyDestination, copyDestination] at bad
        have hLane : lane < n := laneFits
        have equal := addressInject (by omega : i < 2 ^ 64) (by omega : done + lane < 2 ^ 64) bad
        omega
      have unchanged := transferOutside wide current (copyDestination initial i) disjoint
      change next.mem.cells (copyDestination initial i) = current.mem.cells (copyDestination initial i) at unchanged
      change next.mem.read8 (copyDestination initial i) = initial.mem.read8 (copySource initial i)
      simpa only [Memory.read8, unchanged] using progress.output i previous
    · let lane := i - done
      have laneFits : lane < transferBytes wide := by change lane < n; dsimp [lane]; omega
      have offset : done + lane = i := by dsimp [lane]; omega
      have direct := transferData wide current lane laneFits
      rw [srcShift, dstShift, offset] at direct
      have readonly : current.mem.cells (copySource initial i) = initial.mem.cells (copySource initial i) :=
        progress.outside _ (entry.disjoint i (by omega))
      change next.mem.read8 (copyDestination initial i) = current.mem.read8 (copySource initial i) at direct
      exact direct.trans (by simp only [Memory.read8, readonly])
  · intro a outside
    have noWrite : ∀ i < transferBytes wide, a ≠ current.readReg64 .x9 + BitVec.ofNat 64 i := by
      intro i inside
      rw [dstShift]
      exact outside (done + i) (by change i < n at inside; omega)
    exact (transferOutside wide current a noWrite).trans (progress.outside a outside)
  · intro a n readable
    exact transferReadable wide current a n (progress.readable a n readable)
  · intro a
    exact (transferPermissions wide current a).trans (progress.permissions a)
  · intro i a b c d
    simpa [copiedOnce, decremented, writtenTransfer, fetchedTransfer, State.setPC, State.advancePC,
      State.setMem, State.writeReg64, RegFile.write, a, b, c, d] using progress.registers i a b c d

end Snappy.FrameUncompress.ARM64
