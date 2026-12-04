import SnappyProofs.FrameUncompress.ARM64NativeOwnership

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (SaveSite saveSites savePair)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

private def fetchEvent (code : Addr) (site : Nat) : Access := ⟨.fetch, code + BitVec.ofNat 64 (4 * site), 4⟩
private def writeEvent (stack : Addr) (offset : Nat) : Access := ⟨.write, stack + BitVec.ofNat 64 offset, 8⟩

def prologueTrace (origin : Invocation) : List Access :=
  let base := (frameRegion origin).base
  [fetchEvent origin.code 0, writeEvent base 0, writeEvent base 8, fetchEvent origin.code 1,
   fetchEvent origin.code 2, writeEvent base 16, writeEvent base 24,
   fetchEvent origin.code 3, writeEvent base 32, writeEvent base 40,
   fetchEvent origin.code 4, writeEvent base 48, writeEvent base 56,
   fetchEvent origin.code 5, writeEvent base 64, writeEvent base 72,
   fetchEvent origin.code 6, writeEvent base 80, writeEvent base 88]

set_option linter.unusedSimpArgs false in
theorem prologueTraceActual {origin : Invocation} (entry : Entry origin) :
    NativeTrace (prologueRows origin.cpu) = prologueTrace origin := by
  have D0 : decoded ⟨0, by decide⟩ = some (.stp .W64 .x29 .lr (.PreIndex .sp (-144))) := by decide +kernel
  have D1 : decoded ⟨1, by decide⟩ = some (.addSubImm .W64 .ADD .x29 .sp 0 false) := by decide +kernel
  have D2 : decoded ⟨2, by decide⟩ = some (.stp .W64 .x19 .x20 (.Offset .sp 16)) := by decide +kernel
  have D3 : decoded ⟨3, by decide⟩ = some (.stp .W64 .x21 .x22 (.Offset .sp 32)) := by decide +kernel
  have D4 : decoded ⟨4, by decide⟩ = some (.stp .W64 .x23 .x24 (.Offset .sp 48)) := by decide +kernel
  have D5 : decoded ⟨5, by decide⟩ = some (.stp .W64 .x25 .x26 (.Offset .sp 64)) := by decide +kernel
  have D6 : decoded ⟨6, by decide⟩ = some (.stp .W64 .x27 .x28 (.Offset .sp 80)) := by decide +kernel
  have wide : (RegWidth.W64 == RegWidth.W32) = false := by decide
  simp [wide, NativeTrace, nativeRow, prologueRows, saveRegisterRows, prologueTrace, D0, D1, D2, D3, D4, D5, D6,
    nativeAccess, Snappy.UncompressBlock.ARM64.instructionAccess, reserved, framed, saveSites, SaveSite.save,
    savePair, State.readReg64, State.advancePC, State.setMem, State.writeReg64, frameBase, frameRegion,
    BitVec.sub_eq_add_neg, BitVec.add_assoc, evalAddrMode, fetchEvent, writeEvent, entry.initialPC, entry.initialSP]

theorem prologueGrants {origin : Invocation} (entry : Entry origin) :
    NativeGrants origin (prologueRows origin.cpu) := by
  intro event observed
  rw [prologueTraceActual entry] at observed
  have slots : ∀ offset ≤ 88, MutableAccess origin (writeEvent (frameRegion origin).base offset) := by
    intro offset fits
    refine ⟨frameRegion origin, by simp [mutableRegions], ?_⟩
    exact frameWindow entry (offset := offset) (n := 8) (by omega) (by decide)
  simp only [prologueTrace, List.mem_cons, List.not_mem_nil, or_false] at observed
  rcases observed with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst event <;>
    (constructor
     · intro h
       cases h
     · intro h
       first | (apply slots; decide) | cases h)

theorem prologuePublic {l r : Invocation} (same : PublicEq l r) : prologueTrace l = prologueTrace r := by
  simp only [prologueTrace, frameRegion, same.code, same.stack]

end Snappy.FrameUncompress.ARM64
