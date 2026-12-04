import SnappyProofs.FrameUncompress.ARM64LoopEntry
import SnappyReference.Frame
import SnappyProofs.FrameUncompress.ARM64ScalarRows

namespace Snappy.FrameUncompress.ARM64

open Arm64
open SnappyReference (Refusal)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private structure RefusalArm where
  entry : Site
  refusal : Refusal
  branch : Option (Site × Addr)

private def arm (i : Fin 8) : RefusalArm :=
  [⟨⟨122, by decide⟩, .corrupt, some (⟨123, by decide⟩, 56)⟩,
   ⟨⟨124, by decide⟩, .bufferTooSmall, some (⟨125, by decide⟩, 48)⟩,
   ⟨⟨126, by decide⟩, .streamIdentifier, some (⟨127, by decide⟩, 40)⟩,
   ⟨⟨128, by decide⟩, .unskippableChunk, some (⟨129, by decide⟩, 32)⟩,
   ⟨⟨130, by decide⟩, .chunkLength, some (⟨131, by decide⟩, 24)⟩,
   ⟨⟨132, by decide⟩, .checksum, some (⟨133, by decide⟩, 16)⟩,
   ⟨⟨134, by decide⟩, .truncated, some (⟨135, by decide⟩, 8)⟩,
   ⟨⟨136, by decide⟩, .tooLong, none⟩][i.val]'i.isLt

private theorem refusalDecoded : ∀ i : Fin 8,
    let row := arm i
    decoded row.entry = some (.moveWide .W64 .MOVZ .x0 (BitVec.ofNat 16 row.refusal.status) 0) ∧
      (BitVec.ofNat 16 row.refusal.status).zeroExtend 64 = BitVec.ofNat 64 row.refusal.status := by
  decide +kernel

private def routeChecked (row : RefusalArm) : Prop :=
  let next := BitVec.ofNat 64 (4 * row.entry.val) + 4#64
  match row.branch with
  | none => next = 548#64
  | some (site, delta) => next = BitVec.ofNat 64 (4 * site.val) ∧
    next + delta = 548#64 ∧ decoded site = some (.b delta)

private instance (row : RefusalArm) : Decidable (routeChecked row) := by
  unfold routeChecked
  cases row.branch <;> infer_instance

private theorem refusalRoutes : ∀ i : Fin 8, routeChecked (arm i) := by decide +kernel

def refusalIndex : Refusal → Fin 8
  | .corrupt => 0
  | .bufferTooSmall => 1
  | .streamIdentifier => 2
  | .unskippableChunk => 3
  | .chunkLength => 4
  | .checksum => 5
  | .truncated => 6
  | .tooLong => 7
  | .tooLarge => 0

def refusalAddress (base : Addr) (reason : Refusal) : Addr :=
  address base (arm (refusalIndex reason)).entry

private def armSites (i : Fin 8) : List Nat :=
  let row := arm i
  row.entry.val :: row.branch.toList.map (fun jump => jump.1.val)

def refusalSites (reason : Refusal) : List Nat := armSites (refusalIndex reason)

theorem refusalSitesScalar (reason : Refusal) : ∀ site : Site,
    site.val ∈ refusalSites reason → (decoded site).any noData = true := by
  have all : ∀ (i : Fin 8) (site : Site), site.val ∈ armSites i → (decoded site).any noData = true := by decide +kernel
  exact all (refusalIndex reason)

theorem refusalWritesStatus {base : Addr} {s : State} (reason : Refusal) (existsArm : reason ≠ .tooLarge)
    (image : Loaded base s.mem) (running : s.status = .Running) (pc : s.pc = refusalAddress base reason) :
    ∃ rows, WrapperSteps base rows s ((s.writeReg64 .x0 (BitVec.ofNat 64 reason.status)).setPC (base + 548#64)) ∧
      rows.length ≤ 2 ∧ rows.map (fun row => row.1.val) = refusalSites reason := by
  let i := refusalIndex reason
  let row := arm i
  have correct : row.refusal = reason := by
    cases reason <;> first | rfl | exact False.elim (existsArm rfl)
  have atEntry : s.pc = address base row.entry := pc
  obtain ⟨inst, widen⟩ := refusalDecoded i
  let moved := (s.writeReg64 .x0 (BitVec.ofNat 64 reason.status)).advancePC
  have writes : (program base).evalInst (.moveWide .W64 .MOVZ .x0 (BitVec.ofNat 16 row.refusal.status) 0) s = moved := by
    rw [moveImmediate]
    change (BitVec.ofNat 16 row.refusal.status).zeroExtend 64 = BitVec.ofNat 64 row.refusal.status at widen
    rw [widen, correct]
  have first := WrapperSteps.one (s := s) row.entry atEntry inst image running writes
  have route : routeChecked row := refusalRoutes i
  unfold routeChecked at route
  cases selected : row.branch with
  | none =>
    rw [selected] at route
    have reached : moved.pc = base + 548#64 := by
      change s.pc + 4#64 = _
      rw [atEntry, address, BitVec.add_assoc, route]
    have finished : moved = (s.writeReg64 .x0 (BitVec.ofNat 64 reason.status)).setPC (base + 548#64) := by
      change moved = moved.setPC (base + 548#64)
      rw [← reached]
      cases moved
      rfl
    refine ⟨_, finished ▸ first, by change 1 ≤ 2; decide, ?_⟩
    change [row.entry.val] = row.entry.val :: row.branch.toList.map (fun jump => jump.1.val)
    rw [selected] <;> rfl
  | some selectedJump =>
    obtain ⟨site, delta⟩ := selectedJump
    rw [selected] at route
    have branchPC : moved.pc = address base site := by
      change s.pc + 4#64 = _
      rw [atEntry, address, address, BitVec.add_assoc, route.1]
    have jumps : (program base).evalInst (.b delta) moved =
        (s.writeReg64 .x0 (BitVec.ofNat 64 reason.status)).setPC (base + 548#64) := by
      have target : moved.pc + delta = base + 548#64 := by
        change s.pc + 4#64 + delta = _
        rw [atEntry, address, BitVec.add_assoc base, BitVec.add_assoc base, route.2.1]
      change moved.setPC (moved.pc + delta) = moved.setPC (base + 548#64)
      rw [target]
    have branch := WrapperSteps.one (s := moved) site branchPC route.2.2 image running jumps
    refine ⟨_, first.append branch, by change 2 ≤ 2; decide, ?_⟩
    change [row.entry.val, site.val] = row.entry.val :: row.branch.toList.map (fun jump => jump.1.val)
    rw [selected] <;> rfl

end Snappy.FrameUncompress.ARM64
