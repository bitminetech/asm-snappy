import SnappyProofs.FrameUncompress.RISCV64FinishOwnership
import SnappyProofs.FrameUncompress.RISCV64Deterministic

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region Event)
open Snappy.GetUncompressedLength.RISCV64 (containedAt)

def frameResult (start : Invocation) : Except SnappyReference.Refusal (ByteArray × Nat) :=
  SnappyReference.frameUncompress start.place.bytes start.place.length start.place.capacity

def finishedCall (start : Invocation) (after : Cursor start) : Invocation :=
  ⟨start.place, after.machine, after.memory, after.cpu⟩

private theorem rawReadByte {start : Invocation} (entry : Entry start) (cursor : Cursor start) (addr : Addr)
    (fits : Within start.place.mutable addr 1) :
    cursor.machine.mem.get? addr.toNat = some (cursor.memory.read8 addr) := by
  have read := entry.grants.read cursor.machine cursor.memory addr 1 cursor.system cursor.permissions
    (let ⟨r, member, safe⟩ := fits; ⟨r, List.mem_append_right _ member, safe⟩) (.inl rfl)
  have mapped := mapped_of_read cursor.memory addr 1 read.accessible
  apply cursor.ram
  simpa [Arm64.Memory.allPerm] using mapped

private theorem rawReadWord {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    {r : Region} (member : r ∈ start.place.mutable) {addr : Addr} (fits : r.contains addr 8) :
    rawWord cursor.machine addr = cursor.memory.read64 addr := by
  have cells (i : Nat) (small : i < 8) :=
    rawReadByte entry cursor (addr + BitVec.ofNat 64 i)
      ⟨r, member, (containedAt (entryMutable entry member) fits small).2⟩
  simp only [rawWord, Arm64.Memory.read64, cells 0 (by decide), cells 1 (by decide), cells 2 (by decide),
    cells 3 (by decide), cells 4 (by decide), cells 5 (by decide), cells 6 (by decide),
    cells 7 (by decide), Option.getD_some]

theorem exactReference {start : Invocation} (entry : Entry start) {after : Cursor start}
    (capacity : after.memory.read64 start.place.output = start.memory.read64 start.place.output)
    (result : match frameResult start with
      | .ok (bytes, used) => Finished start after 0#64 ∧ Published start after.memory used bytes
      | .error why => Finished start after (BitVec.ofNat 64 why.status)) :
    ReferenceAt start (finishedCall start after) := by
  let p := start.place
  have output : p.outputBytes ∈ p.mutable := by simp [Placement.mutable]
  have hold := outputContained entry (offset := 0) (length := 8)
    (by change 0 + 8 ≤ max 8 p.capacity; omega)
  have atCapacity : p.outputBytes.contains p.output 8 := by simpa using hold
  have rawAfter := rawReadWord entry after output atCapacity
  have rawBefore := rawReadWord entry (initialCursor entry) output atCapacity
  refine ⟨rawAfter.trans (capacity.trans rawBefore.symm), ?_⟩
  change match frameResult start with
    | .ok (bytes, used) => _
    | .error why => _
  cases answer : frameResult start with
  | error why =>
    rw [answer] at result
    exact (after.registers.gprs 10).trans (congrArg some result.status)
  | ok pair =>
    obtain ⟨bytes, used⟩ := pair
    rw [answer] at result
    obtain ⟨done, observed⟩ := result
    have room := observed.outputRoom
    have consumed : p.consumedWord.contains p.consumed 8 := ⟨Nat.le_refl _, Nat.le_refl _⟩
    have ptr : p.outputBytes.contains (p.output + 8#64) 8 :=
      outputContained entry (offset := 8) (length := 8) (by omega)
    have size : p.outputBytes.contains (p.output + 16#64) 8 :=
      outputContained entry (offset := 16) (length := 8) (by omega)
    refine ⟨(after.registers.gprs 10).trans (congrArg some done.status), observed.length,
      (rawReadWord entry after (by simp [p, Placement.mutable]) consumed).trans observed.consumed,
      (rawReadWord entry after output ptr).trans observed.dataWord,
      (rawReadWord entry after output size).trans observed.sizeWord, ?_⟩
    intro i small
    have lane : p.outputBytes.contains (p.output + 24#64 + BitVec.ofNat 64 i) 1 := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 (24 + i) = 24#64 + BitVec.ofNat 64 i from BitVec.ofNat_add 24 i]
      exact outputContained entry (offset := 24 + i) (length := 1) (by omega)
    change after.machine.mem.get? (p.output + 24#64 + BitVec.ofNat 64 i).toNat = some (bytes[i]'small).toBitVec
    rw [rawReadByte entry after _ ⟨_, output, lane⟩, observed.output i small, getElem!_pos bytes i small]

end Snappy.FrameUncompress.RISCV64
