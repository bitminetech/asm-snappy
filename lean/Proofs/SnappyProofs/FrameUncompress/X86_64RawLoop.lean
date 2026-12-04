import SnappyProofs.FrameUncompress.X86_64RawIteration

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region distinctAddresses)
open Snappy.GetUncompressedLength.X86_64 (validSubregion)

def CopyWidth.loopEvents (width : CopyWidth) (p : Placement) (source destination : Val) : Nat → List (List Access)
  | 0 => width.guardEvents p.code
  | iterations + 1 =>
      width.iterationEvents p.code source destination ++ width.loopEvents p
        (source + width.stepAmount) (destination + width.stepAmount) iterations

structure CopyLoopInput (start : Invocation) (s : Cpu) (width : CopyWidth) (iterations tail : Nat) : Prop where
  pc : s.rip = start.place.code + BitVec.ofNat 64 width.guardPC
  live : s.ms = none
  cells : CellFrame start s.mem
  count : s.regs.rdi.toNat = width.size.bytes * iterations + tail
  small : tail < width.size.bytes
  source : start.place.framedBytes.contains s.regs.rsi (width.size.bytes * iterations)
  destination : start.place.outputBytes.contains s.regs.rdx (width.size.bytes * iterations)

structure CopyLoopOutput (start : Invocation) (s final : Cpu) (width : CopyWidth) (iterations tail : Nat) : Prop where
  pc : final.rip = start.place.code + BitVec.ofNat 64 width.afterCopy
  live : final.ms = none
  cells : CellFrame start final.mem
  remaining : final.regs.rdi.toNat = tail
  source : final.regs.rsi = s.regs.rsi + BitVec.ofNat 64 (width.size.bytes * iterations)
  destination : final.regs.rdx = s.regs.rdx + BitVec.ofNat 64 (width.size.bytes * iterations)
  contents : ∀ i < width.size.bytes * iterations,
    final.mem.read (s.regs.rdx + BitVec.ofNat 64 i) = start.cpu.mem.read (s.regs.rsi + BitVec.ofNat 64 i)
  unchanged : ∀ a, ¬(⟨s.regs.rdx, width.size.bytes * iterations⟩ : Region).contains a 1 →
    final.mem.read a = s.mem.read a
  keep : ∀ r : GPR, r ≠ .rax → r ≠ .rsi → r ≠ .rdx → r ≠ .rdi →
    final.regs.get r = s.regs.get r

private theorem locationAdd {region : Region} {ptr : Val} {n off : Nat}
    (inside : region.contains ptr n) (shift : off ≤ n) (endValid : ptr.toNat + off < 2 ^ 64) :
    region.contains (ptr + BitVec.ofNat 64 off) (n - off) := by
  obtain ⟨left, right⟩ := inside
  show region.base.toNat ≤ (ptr + BitVec.ofNat 64 off).toNat ∧
    (ptr + BitVec.ofNat 64 off).toNat + (n - off) ≤ region.base.toNat + region.size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt endValid]
  omega

private theorem addressAdd (left : Val) (first second : Nat) :
    left + BitVec.ofNat 64 first + BitVec.ofNat 64 second = left + BitVec.ofNat 64 (first + second) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem sourceOriginal {start : Invocation} (entry : Entry start) {m : Mem} (memory : CellFrame start m)
    {ptr : Val} {n i : Nat} (source : start.place.framedBytes.contains ptr n) (lane : i < n) :
    m.read (ptr + BitVec.ofNat 64 i) = start.cpu.mem.read (ptr + BitVec.ofNat 64 i) := by
  have borrowed : start.place.framedBytes ∈ start.place.borrowed := by simp [Placement.borrowed]
  have loc := laneInRegion (entry.borrowedValid borrowed) source lane
  exact memory _ (outsideWrites entry (List.mem_append_right _ borrowed) loc)

set_option maxRecDepth 25000 in
private theorem lowRegion {start : Invocation} (entry : Entry start) {r : Region}
    (member : r ∈ start.place.borrowed ++ start.place.mutable) :
    r.base.toNat + r.size ≤ 2 ^ 47 :=
  entry.mapped r (by simpa only [List.append_assoc] using List.mem_append_right start.place.codeRegions member)

private theorem offsetNat {region : Region} {ptr : Val} {off n : Nat}
    (mapped : region.base.toNat + region.size ≤ 2 ^ 47)
    (owned : region.contains ptr n) (inside : off ≤ n) :
    (ptr + BitVec.ofNat 64 off).toNat = ptr.toNat + off := by
  have limit := owned.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : ptr.toNat + off < 2 ^ 64)]

private theorem regionTailSubset {dst : Val} {n skip : Nat}
    (extent : dst.toNat + n ≤ 2 ^ 47) (split : skip ≤ n) {a : Val}
    (after : (⟨dst + BitVec.ofNat 64 skip, n - skip⟩ : Region).contains a 1) :
    (⟨dst, n⟩ : Region).contains a 1 := by
  have pointer : (dst + BitVec.ofNat 64 skip).toNat = dst.toNat + skip := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : skip < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : dst.toNat + skip < 2 ^ 64)]
  obtain ⟨lower, upper⟩ := after
  change (dst + BitVec.ofNat 64 skip).toNat ≤ a.toNat at lower
  change a.toNat + 1 ≤ (dst + BitVec.ofNat 64 skip).toNat + (n - skip) at upper
  change dst.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ dst.toNat + n
  omega

set_option maxRecDepth 28000 in
set_option maxHeartbeats 14000000 in
theorem replayCopyLoop {start : Invocation} (entry : Entry start) (width : CopyWidth) (tail : Nat)
    {s : Cpu} {iterations : Nat} (input : CopyLoopInput start s width iterations tail) :
    ∃ final, Path start.place.code (width.loopEvents start.place s.regs.rsi s.regs.rdx iterations) s final ∧
      CopyLoopOutput start s final width iterations tail := by
  induction iterations generalizing s with
  | zero =>
    obtain ⟨next, path, atPC, regs, mem, live⟩ := replayCopyGate entry width input.pc input.live input.cells
    have finished : width.tooSmall s := by
      unfold CopyWidth.tooSmall
      rw [input.count, Nat.mul_zero, Nat.zero_add]
      exact input.small
    rw [ite_eq_left finished] at atPC
    refine ⟨next, path, ⟨atPC, live, mem.symm ▸ input.cells, ?_, ?_, ?_, ?_,
      (fun address _ => congrArg (fun m : Mem => m.read address) mem), fun r _ _ _ _ => congrArg (·.get r) regs⟩⟩
    · rw [regs, input.count]
      simp
    · rw [regs]
      simp
    · rw [regs]
      simp
    · simp
  | succ iterations ih =>
    let step := width.size.bytes
    have stepPositive : 0 < step := by cases width <;> decide
    have stepFits : step ≤ 8 := by cases width <;> decide
    have amount : width.stepAmount = BitVec.ofNat 64 step := rfl
    have total : step * (iterations + 1) = step + step * iterations := by rw [Nat.mul_succ, Nat.add_comm]
    have originalCount : s.regs.rdi.toNat = step + step * iterations + tail := by
      change s.regs.rdi.toNat = _
      rw [← total]
      exact input.count
    have enough : step ≤ s.regs.rdi.toNat := by omega
    have ownedIn : start.place.framedBytes ∈ start.place.borrowed := by simp [Placement.borrowed]
    have ownedOut : start.place.outputBytes ∈ start.place.mutable := by simp [Placement.mutable]
    have inputMapped := lowRegion entry (List.mem_append_left _ ownedIn)
    have destMapped := lowRegion entry (List.mem_append_right _ ownedOut)
    have inputWhole := input.source
    have outputWhole := input.destination
    change start.place.framedBytes.contains s.regs.rsi (step * (iterations + 1)) at inputWhole
    change start.place.outputBytes.contains s.regs.rdx (step * (iterations + 1)) at outputWhole
    rw [total] at inputWhole outputWhole
    have inputEnd := inputWhole.2
    have destinationEnd := outputWhole.2
    have allDst : s.regs.rdx.toNat + (step + step * iterations) ≤ 2 ^ 47 :=
      Nat.le_trans destinationEnd destMapped
    have allSrc : s.regs.rsi.toNat + (step + step * iterations) ≤ 2 ^ 47 :=
      Nat.le_trans inputEnd inputMapped
    have part : start.place.outputBytes.contains s.regs.rdx step := by
      refine ⟨outputWhole.1, ?_⟩
      omega
    obtain ⟨middle, firstPath, first⟩ := replayCopyIteration entry width input.pc input.live input.cells enough part
    have movedSource : middle.regs.rsi = s.regs.rsi + BitVec.ofNat 64 step := first.source
    have movedDestination : middle.regs.rdx = s.regs.rdx + BitVec.ofNat 64 step := first.target
    have shiftedCount : middle.regs.rdi.toNat = step * iterations + tail := by
      rw [first.remaining, amount]
      have stepNat : (BitVec.ofNat 64 step).toNat = step := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have small : BitVec.ofNat 64 step ≤ s.regs.rdi := by
        change (BitVec.ofNat 64 step).toNat ≤ s.regs.rdi.toNat
        rw [stepNat]
        exact enough
      rw [BitVec.toNat_sub_of_le small, stepNat, originalCount]
      omega
    have sourceTail := locationAdd inputWhole (off := step) (by omega) (by omega)
    have destTail := locationAdd outputWhole (off := step) (by omega) (by omega)
    have restInput : CopyLoopInput start middle width iterations tail := by
      refine ⟨first.pc, first.live, first.frame, shiftedCount, input.small, ?_, ?_⟩
      · rw [movedSource]
        simpa only [Nat.add_sub_cancel_left] using sourceTail
      · rw [movedDestination]
        simpa only [Nat.add_sub_cancel_left] using destTail
    obtain ⟨final, restPath, rest⟩ := ih restInput
    have fullPath : Path start.place.code (width.loopEvents start.place s.regs.rsi s.regs.rdx (iterations + 1)) s final := by
      rw [movedSource, movedDestination] at restPath
      exact firstPath.append restPath
    have dstBase : middle.regs.rdx.toNat = s.regs.rdx.toNat + step := by
      rw [movedDestination, offsetNat destMapped outputWhole (by omega)]
    refine ⟨final, fullPath, ⟨rest.pc, rest.live, rest.cells, rest.remaining, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [rest.source, movedSource, addressAdd]
      change s.regs.rsi + BitVec.ofNat 64 (step + step * iterations) =
        s.regs.rsi + BitVec.ofNat 64 (step * (iterations + 1))
      rw [total]
    · rw [rest.destination, movedDestination, addressAdd]
      change s.regs.rdx + BitVec.ofNat 64 (step + step * iterations) =
        s.regs.rdx + BitVec.ofNat 64 (step * (iterations + 1))
      rw [total]
    · intro i within
      change i < step * (iterations + 1) at within
      rw [total] at within
      by_cases earlier : i < step
      · have beforeTail : ¬(⟨middle.regs.rdx, step * iterations⟩ : Region).contains
            (s.regs.rdx + BitVec.ofNat 64 i) 1 := by
          intro bad
          have tooSmall := bad.1
          change middle.regs.rdx.toNat ≤ (s.regs.rdx + BitVec.ofNat 64 i).toNat at tooSmall
          rw [dstBase, offsetNat destMapped outputWhole (by omega)] at tooSmall
          omega
        rw [rest.unchanged _ beforeTail, first.memory]
        have copied := Snappy.UncompressBlock.X86_64.read_copyN (m := s.mem) (source := s.regs.rsi)
          (destination := s.regs.rdx) earlier stepFits
        exact copied.trans (sourceOriginal entry input.cells inputWhole (by omega))
      · have index : i = step + (i - step) := by omega
        have later : i - step < step * iterations := by omega
        have compared := rest.contents (i - step) later
        rw [movedDestination, movedSource, addressAdd, addressAdd, ← index] at compared
        exact compared
    · intro address outside
      have outsideTail : ¬(⟨middle.regs.rdx, step * iterations⟩ : Region).contains address 1 := by
        intro touched
        apply outside
        change (⟨s.regs.rdx, step * (iterations + 1)⟩ : Region).contains address 1
        rw [total]
        rw [movedDestination] at touched
        exact regionTailSubset allDst (by omega : step ≤ step + step * iterations)
          (by simpa only [Nat.add_sub_cancel_left] using touched)
      have outsideFirst : ¬(⟨s.regs.rdx, step⟩ : Region).contains address 1 := by
        intro touched
        apply outside
        change (⟨s.regs.rdx, step * (iterations + 1)⟩ : Region).contains address 1
        rw [total]
        refine ⟨touched.1, ?_⟩
        have upper := touched.2
        change address.toNat + 1 ≤ s.regs.rdx.toNat + step at upper
        change address.toNat + 1 ≤ s.regs.rdx.toNat + (step + step * iterations)
        omega
      rw [rest.unchanged _ outsideTail, first.memory]
      exact storeOutside s.mem (validSubregion (inner := ⟨s.regs.rdx, step⟩) (entry.mutableValid ownedOut) part)
        (by change _ ≤ _ ∧ _ ≤ _; exact ⟨Nat.le_refl _, Nat.le_refl _⟩) _ outsideFirst
    · intro r notRax notSource notOutput notCount
      exact (rest.keep r notRax notSource notOutput notCount).trans
        (first.keep r notRax notSource notOutput notCount)

end Snappy.FrameUncompress.X86_64
