import SnappyProofs.FrameUncompress.RISCV64RawIteration
import SnappyProofs.FrameUncompress.RISCV64HeaderValue

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site containsOffset)

def copyAddress (base : Addr) (offset : Nat) : Addr := base + BitVec.ofNat 64 offset

def rawCopyTrace (p : Placement) (source dest length : Nat) : List Event :=
  ((List.range length).flatMap fun i => copyByteEvents p
    (copyAddress p.data (source + i)) (copyAddress p.output (dest + i))) ++ [site p.code 234 4]

def rawCopyMemory (p : Placement) (m : Memory) (source dest length : Nat) : Memory :=
  (List.range length).foldl (fun mem i => mem.write8 (copyAddress p.output (dest + i))
    (m.read8 (copyAddress p.data (source + i)))) m

private theorem nextAddr (base : Addr) (n : Nat) :
    copyAddress base n + 1#64 = copyAddress base (n + 1) := by
  unfold copyAddress
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem foldlPointwise {α β : Type} {xs : List α} {f g : β → α → β} {init : β}
    (point : ∀ a ∈ xs, ∀ b, f b a = g b a) : xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons, List.foldl_cons, point a (by simp) init]
    exact ih (fun x mem => point x (List.mem_cons_of_mem a mem))

theorem rawCopyReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    (source dest length : Nat)
    (pc : before.cpu.pc = start.place.code + 234#64)
    (src : before.cpu.reg 7 = copyAddress start.place.data source)
    (dst : before.cpu.reg 5 = copyAddress start.place.output dest)
    (count : before.cpu.reg 30 = BitVec.ofNat 64 length)
    (srcFits : source + length ≤ start.place.bytes.size)
    (dstFits : dest + length ≤ start.place.outputBytes.size) :
    ∃ after : Cursor start, Path start.place.code (rawCopyTrace start.place source dest length)
        before.machine after.machine ∧
      after.cpu.pc = start.place.code + 254#64 ∧
      (∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 30 → after.cpu.reg r = before.cpu.reg r) ∧
      after.memory = rawCopyMemory start.place before.memory source dest length := by
  have srcRegion : start.place.encoded ∈ start.place.borrowed := by simp [Placement.borrowed]
  have srcValid := entry.mapped _ (List.mem_append_left _ (List.mem_append_right _ srcRegion))
  have destRegion : start.place.outputBytes ∈ start.place.mutable := by simp [Placement.mutable]
  have destValid := entryMutable entry destRegion
  have bound := entry.dataEnd
  induction length generalizing before source dest with
  | zero =>
    obtain ⟨after, step, view, mem⟩ := copyDone entry before pc (by rw [count])
    exact ⟨after, Path.step step (.done _), congrArg CPU.pc view,
      fun r _ _ _ _ => by rw [view]; rfl, mem⟩
  | succ length ih =>
    have positive : before.cpu.reg 30 ≠ 0#64 := by
      intro zero
      have n := congrArg BitVec.toNat (count.symm.trans zero)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at n
      change length + 1 = 0 at n
      omega
    have srcOwn : Within (start.place.borrowed ++ start.place.mutable) (before.cpu.reg 7) 1 := by
      rw [src]
      exact ⟨_, List.mem_append_left _ srcRegion,
        containsOffset srcValid (offset := source) (width := 1) (by change _ ≤ start.place.bytes.size; omega) (by decide)⟩
    have dstOwn : Within start.place.mutable (before.cpu.reg 5) 1 := by
      rw [dst]
      exact ⟨_, destRegion, containsOffset destValid (offset := dest) (width := 1) (by omega) (by decide)⟩
    obtain ⟨middle, first, step⟩ := copyOneByte entry before pc positive srcOwn dstOwn
    have sourceNext : middle.cpu.reg 7 = copyAddress start.place.data (source + 1) := by rw [step.source, src, nextAddr]
    have destNext : middle.cpu.reg 5 = copyAddress start.place.output (dest + 1) := by rw [step.destination, dst, nextAddr]
    have countNext : middle.cpu.reg 30 = BitVec.ofNat 64 length := by
      rw [step.count, count, BitVec.ofNat_add]
      bv_omega
    obtain ⟨after, tail, ret, kept, mem⟩ := ih middle (source + 1) (dest + 1)
      step.pc sourceNext destNext countNext (by omega) (by omega)
    rw [src, dst] at first
    refine ⟨after, ?_, ret, fun r h5 h6 h7 h30 => (kept r h5 h6 h7 h30).trans (step.kept r h5 h6 h7 h30), ?_⟩
    · have joined := first.append tail
      unfold rawCopyTrace at joined ⊢
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.append_assoc]
      simpa only [Function.comp_apply, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1] using joined
    · rw [mem]
      unfold rawCopyMemory
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      rw [step.memory, src, dst]
      simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
      apply foldlPointwise
      intro i hi state
      congr 1
      have small : i < length := List.mem_range.mp hi
      have inRange : source + (i + 1) < start.place.bytes.size := by omega
      rw [← show middle.memory = before.memory.write8 (copyAddress start.place.output dest)
        (before.memory.read8 (copyAddress start.place.data source)) from by rw [step.memory, src, dst]]
      exact (sourceByte entry middle _ inRange).trans (sourceByte entry before _ inRange).symm

end Snappy.FrameUncompress.RISCV64
