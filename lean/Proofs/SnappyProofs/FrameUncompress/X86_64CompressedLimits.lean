import SnappyProofs.FrameUncompress.X86_64BlockAdjust
import SnappyProofs.FrameUncompress.X86_64CompressedReader

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

def compressedLimit (declared need : Nat) : Except SnappyReference.Refusal Unit :=
  if 65536 < declared then .error .chunkLength
  else if need < declared then .error .tooLong
  else .ok ()

def compressedLimitEvents (p : Placement) (declared : Nat) : List (List Access) :=
  DataGate.decodedLimit.events p ++
    if 65536 < declared then [] else blockSlackEvents p ++ DataGate.decodedCapacity.events p

structure CompressedLimitResult (start : Invocation) (before after : Cpu)
    (declared need : Nat) : Prop where
  pc : after.rip = start.place.code +
    BitVec.ofNat 64 (if 65536 < declared then 526 else if need < declared then 547 else 367)
  live : after.ms = none
  memory : after.mem = before.mem
  kept : CompressedRegisters after = CompressedRegisters before
  args : after.regs.rax = before.regs.rax ∧ after.regs.rcx = before.regs.rcx ∧
    after.regs.rsp = before.regs.rsp

theorem replayCompressedLimitsDetailed {start : Invocation} (entry : Entry start) {s : Cpu}
    {declared produced need : Nat}
    (pc : s.rip = start.place.code + 340#64) (live : s.ms = none)
    (memory : CellFrame start s.mem)
    (count : s.regs.rax.toNat = declared)
    (made : s.regs.rbp = BitVec.ofNat 64 produced)
    (wanted : s.regs.r13 = BitVec.ofNat 64 (produced + need))
    (fits : produced + need < 2 ^ 64) :
    ∃ final trace, Path start.place.code trace s final ∧ trace.length ≤ 6 ∧
      CompressedLimitResult start s final declared need ∧ trace = compressedLimitEvents start.place declared := by
  obtain ⟨a, p0, aLive, aRegs, aMem, aPC, aKept⟩ :=
    replayDataGateDetailed entry .decodedLimit pc live memory
  have large : DataGate.decodedLimit.rejects s ↔ 65536 < declared := by
    change 65536 < s.regs.rax.toNat ↔ _
    rw [count]
  by_cases over : 65536 < declared
  · have reject := large.mpr over
    refine ⟨a, _, p0, by change 2 ≤ 6; decide, ⟨?_, aLive, aMem, aKept, ?_⟩, by simp [compressedLimitEvents, over]⟩
    · rw [ite_eq_left over, aPC, ite_eq_left reject]
      rfl
    · rw [aRegs]
      exact ⟨rfl, rfl, rfl⟩
  · have accepted : ¬DataGate.decodedLimit.rejects s := fun reject => over (large.mp reject)
    rw [ite_eq_right accepted] at aPC
    obtain ⟨b, p1, bPC, bLive, bMem, bRegs, bKept⟩ :=
      replayBlockSlackDetailed entry aPC aLive (aMem.symm ▸ memory)
    obtain ⟨final, p2, finalLive, finalRegs, finalMem, finalPC, finalKept⟩ :=
      replayDataGateDetailed entry .decodedCapacity bPC bLive (bMem.symm ▸ aMem.symm ▸ memory)
    have available : b.regs.rdx.toNat = need := by
      rw [bRegs, aRegs]
      change (s.regs.r13 - s.regs.rbp).toNat = need
      rw [wanted, made, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have low : produced < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt low]
      have subtract : 2 ^ 64 - produced + (produced + need) = 2 ^ 64 + need := by omega
      rw [subtract, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : need < 2 ^ 64)]
    have bCount : b.regs.rax.toNat = declared := by
      rw [bRegs, aRegs]
      exact count
    have past : DataGate.decodedCapacity.rejects b ↔ need < declared := by
      change b.regs.rdx.toNat < b.regs.rax.toNat ↔ _
      rw [available, bCount]
    refine ⟨final, _, p0.append (p1.append p2), by change 6 ≤ 6; decide,
      ⟨?_, finalLive, finalMem.trans (bMem.trans aMem), finalKept.trans (bKept.trans aKept), ?_⟩, by simp [compressedLimitEvents, over]⟩
    · rw [ite_eq_right over, finalPC]
      by_cases short : need < declared
      · rw [ite_eq_left short, ite_eq_left (past.mpr short)]
        rfl
      · rw [ite_eq_right short, ite_eq_right (fun reject => short (past.mp reject))]
        rfl
    · rw [finalRegs, bRegs, aRegs]
      exact ⟨rfl, rfl, rfl⟩

theorem replayCompressedLimits {start : Invocation} (entry : Entry start) {s : Cpu}
    {declared produced need : Nat}
    (pc : s.rip = start.place.code + 340#64) (live : s.ms = none)
    (memory : CellFrame start s.mem)
    (count : s.regs.rax.toNat = declared)
    (made : s.regs.rbp = BitVec.ofNat 64 produced)
    (wanted : s.regs.r13 = BitVec.ofNat 64 (produced + need))
    (fits : produced + need < 2 ^ 64) :
    ∃ final trace, Path start.place.code trace s final ∧ trace.length ≤ 6 ∧
      CompressedLimitResult start s final declared need := by
  obtain ⟨final, trace, ran, bound, result, _⟩ :=
    replayCompressedLimitsDetailed entry pc live memory count made wanted fits
  exact ⟨final, trace, ran, bound, result⟩

end Snappy.FrameUncompress.X86_64
