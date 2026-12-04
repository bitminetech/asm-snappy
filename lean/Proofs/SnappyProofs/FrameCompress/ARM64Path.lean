import SnappyProofs.FrameCompress.ARM64Image
import SnappyProofs.UncompressBlock.ARM64Memory

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.UncompressBlock.ARM64 (Access)

def instructionAccess (state : State) (instruction : Instr) : List Access :=
  match instruction with
  | .stp width _ _ mode =>
    let n := if width == .W32 then 4 else 8
    let address := (evalAddrMode state mode).1
    [⟨.fetch, state.pc, 4⟩, ⟨.write, address, n⟩, ⟨.write, address + BitVec.ofNat 64 n, n⟩]
  | _ => Snappy.UncompressBlock.ARM64.instructionAccess state instruction

inductive LocalPath (base : Addr) : Nat → List Access → State → State → Prop where
  | done (state : State) : LocalPath base 0 [] state state
  | next {before after : State} {n : Nat} {trace : List Access} {ins : Instr}
      (index : Fin Image.arm64Words.length)
      (pc : before.pc = base + BitVec.ofNat 64 (4 * index.val))
      (instruction : decoded index = some ins)
      (image : Loaded base before.mem) (running : before.status = .Running)
      (tail : LocalPath base n trace ((program base).evalInst ins before) after) :
    LocalPath base (n + 1) (instructionAccess before ins ++ trace) before after

theorem LocalPath.one {base : Addr} {before after : State} {ins : Instr}
    (index : Fin Image.arm64Words.length) (pc : before.pc = base + BitVec.ofNat 64 (4 * index.val))
    (instruction : decoded index = some ins) (image : Loaded base before.mem)
    (running : before.status = .Running) (effect : (program base).evalInst ins before = after) :
    LocalPath base 1 (instructionAccess before ins) before after := by
  have step := LocalPath.next index pc instruction image running (.done ((program base).evalInst ins before))
  rw [effect, List.append_nil] at step
  exact step

theorem LocalPath.append {base : Addr} {n m : Nat} {head tail : List Access} {before mid after : State}
    (first : LocalPath base n head before mid) (second : LocalPath base m tail mid after) :
    LocalPath base (n + m) (head ++ tail) before after := by
  induction first with
  | done => simpa only [Nat.zero_add, List.nil_append] using second
  | next index pc decoded image running _ ih =>
    simpa only [Nat.succ_add, List.append_assoc] using LocalPath.next index pc decoded image running (ih second)

theorem LocalPath.actual {base : Addr} {n : Nat} {trace : List Access} {before after : State}
    (path : LocalPath base n trace before after) : Steps (program base) before after := by
  induction path with
  | done => exact .refl _
  | next site pc ins image live _ ih => exact .step (stepAt image live site pc ins) ih

theorem Loaded.cells {base : Addr} {memory after : Memory}
    (loaded : Loaded base memory) (permissions : ∀ a, after.perm a = memory.perm a)
    (cells : ∀ (site : Fin Image.arm64Words.length) lane, lane < 4 →
      after.cells (base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane) =
      memory.cells (base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane)) :
    Loaded base after := by
  intro site
  obtain ⟨aligned, executable, word⟩ := loaded site
  refine ⟨aligned, ?_, ?_⟩
  · simpa only [Memory.canExec, allPerm_eq permissions] using executable
  · have zero : after.cells (base + BitVec.ofNat 64 (4 * site.val)) =
        memory.cells (base + BitVec.ofNat 64 (4 * site.val)) := by
      simpa using cells site 0 (by decide)
    simpa [Memory.read32, Memory.read8, zero, cells site 1 (by decide), cells site 2 (by decide),
      cells site 3 (by decide)] using word

theorem Loaded.write64 {base : Addr} {memory : Memory} (loaded : Loaded base memory)
    (address value : Addr) (outside : ∀ (site : Fin Image.arm64Words.length) lane, lane < 4 →
      ∀ i < 8, base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠ address + BitVec.ofNat 64 i) :
    Loaded base (memory.write64 address value) := by
  refine loaded.cells (fun a => write64_perm memory address a value) ?_
  intro site lane inside
  exact write64_cells_outside memory address _ value (outside site lane inside)

end Snappy.FrameCompress.ARM64
