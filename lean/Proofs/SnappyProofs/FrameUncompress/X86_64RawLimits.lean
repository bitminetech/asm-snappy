import SnappyProofs.FrameUncompress.X86_64RawBody
import SnappyProofs.FrameUncompress.X86_64DataGate
import SnappyProofs.FrameUncompress.X86_64Refuse

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

def rawLimitError (width slack : Nat) : Option Refusal :=
  if 65536 < width then some .chunkLength else if slack < width then some .longOutput else none

def rawLimitEvents (p : Placement) (width : Nat) : List (List Access) :=
  DataGate.rawLimit.events p ++ if 65536 < width then [] else DataGate.rawCapacity.events p

structure RawLimitsResult (start : Invocation) (s final : Cpu) (width slack : Nat) : Prop where
  pc : final.rip = start.place.code + (match rawLimitError width slack with
    | none => 235#64
    | some refused => BitVec.ofNat 64 refused.offset)
  live : final.ms = none
  memory : final.mem = s.mem
  regs : final.regs = s.regs

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem replayRawLimits {start : Invocation} (entry : Entry start) {s : Cpu} {width slack : Nat}
    (pc : s.rip = start.place.code + 213#64) (live : s.ms = none) (cells : CellFrame start s.mem)
    (length : s.regs.rdi.toNat = width) (remaining : s.regs.r8.toNat = slack) :
    ∃ final, Path start.place.code (rawLimitEvents start.place width) s final ∧
      RawLimitsResult start s final width slack := by
  obtain ⟨a, p0, aLive, aRegs, aMem, aPC⟩ := replayDataGate entry .rawLimit pc live cells
  have first : DataGate.rawLimit.rejects s ↔ 65536 < width := by
    change 65536 < s.regs.rdi.toNat ↔ _
    rw [length]
  by_cases large : 65536 < width
  · have yes := first.mpr large
    refine ⟨a, ?_, ⟨?_, aLive, aMem, aRegs⟩⟩
    · simpa [rawLimitEvents, large] using p0
    · rw [aPC, ite_eq_left yes]
      simp [rawLimitError, large, Refusal.offset, DataGate.refusal]
  have aNext : a.rip = start.place.code + 226#64 := by
    rw [aPC, ite_eq_right (fun h => large (first.mp h))]
    rfl
  obtain ⟨final, p1, bLive, bRegs, bMem, bPC⟩ := replayDataGate entry .rawCapacity aNext aLive (aMem.symm ▸ cells)
  have second : DataGate.rawCapacity.rejects a ↔ slack < width := by
    change a.regs.r8.toNat < a.regs.rdi.toNat ↔ _
    rw [aRegs, length, remaining]
  refine ⟨final, by simpa [rawLimitEvents, large] using p0.append p1,
    ⟨?_, bLive, bMem.trans aMem, bRegs.trans aRegs⟩⟩
  by_cases tight : slack < width
  · rw [bPC, ite_eq_left (second.mpr tight)]
    simp [rawLimitError, large, tight, Refusal.offset, DataGate.refusal]
  · rw [bPC, ite_eq_right (fun h => tight (second.mp h))]
    simp [rawLimitError, large, tight, DataGate.next, DataGate.start, DataGate.length]

end Snappy.FrameUncompress.X86_64
