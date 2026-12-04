import SnappyProofs.ReadLength.RISCV64FetchedGroupPrefix
import SnappyProofs.ReadLength.RISCV64FetchedTail
import SnappyProofs.ReadLength.RISCV64Group

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

set_option maxHeartbeats 12000000

def byteGroupEvents (base : Addr) (s : CPU) (memory : Memory) : List Event :=
  groupPrefixEvents base (byteAddress s) ++
    (if s.reg 15#5 = 28#64 then sites base [(30, 2), (32, 4)] else []) ++
    if groupOverflow s memory then [] else payloadEvents base (byteValue memory s)

def byteGroupTarget (s : CPU) (memory : Memory) : Nat :=
  if groupOverflow s memory then 70 else if (byteValue memory s).toNat < 128 then 60 else 10

private theorem eligibleFetched {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    {m : RegisterMachine} {s v : CPU}
    (here : ReadOnlyCursor call m v (if groupOverflow s call.memory then 70 else 36))
    (byte : v.reg 17#5 = byteValue call.memory s) (a14 : v.reg 14#5 = s.reg 14#5)
    (a15 : v.reg 15#5 = s.reg 15#5) (a16 : v.reg 16#5 = s.reg 16#5 + 1#64)
    (frame : groupFrame s v) :
    ∃ t u, FetchedPath call.call.codeBase
      (if groupOverflow s call.memory then [] else payloadEvents call.call.codeBase (byteValue call.memory s)) m t ∧
      ReadOnlyCursor call t u (byteGroupTarget s call.memory) ∧
      groupFrame s u ∧ byteGroupResult s u call.memory call.call.codeBase := by
  by_cases overflow : groupOverflow s call.memory
  · rw [ite_eq_left overflow] at here ⊢
    refine ⟨m, v, .refl _ _, ?_, frame, a16, ?_⟩
    · simpa only [byteGroupTarget, ite_eq_left overflow] using here
    · rw [ite_eq_left overflow]
      exact here.pc
  · rw [ite_eq_right overflow] at here ⊢
    obtain ⟨t, u, ran, cursor, value, used, shift, kept⟩ := groupTailFetched entry policy here
    rw [byte] at ran cursor shift
    refine ⟨t, u, ran, ?_, ?_, used.trans a16, ?_⟩
    · simpa only [byteGroupTarget, ite_eq_right overflow] using cursor
    · exact ⟨kept.1.trans frame.1, kept.2.1.trans frame.2.1,
        kept.2.2.1.trans frame.2.2.1, kept.2.2.2.trans frame.2.2.2⟩
    · rw [ite_eq_right overflow]
      have payload : newPayload v =
          (byteValue call.memory s &&& (127 : Addr)) <<< ((s.reg 15#5).setWidth 6).toNat := by
        change (v.reg 17#5 &&& (127 : Addr)) <<< ((v.reg 15#5).setWidth 6).toNat = _
        rw [byte, a15]
      rw [value, a14, payload]
      refine ⟨rfl, ?_⟩
      by_cases last : (byteValue call.memory s).toNat < 128
      · rw [ite_eq_left last] at cursor ⊢
        exact cursor.pc
      · rw [ite_eq_right last] at cursor shift ⊢
        exact ⟨cursor.pc, shift.trans (congrArg (· + 7#64) a15)⟩

theorem byteGroupFetched {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    (grants : AccessGrants call) {m : RegisterMachine} {s : CPU} (here : ReadOnlyCursor call m s 10)
    (source : s.reg 12#5 = call.call.input.base)
    (count : (s.reg 13#5).toNat = call.call.bytes.length)
    (within : (s.reg 16#5).toNat < call.call.bytes.length) :
    ∃ t v, FetchedPath call.call.codeBase (byteGroupEvents call.call.codeBase s call.memory) m t ∧
      ReadOnlyCursor call t v (byteGroupTarget s call.memory) ∧ groupFrame s v ∧
      byteGroupResult s v call.memory call.call.codeBase := by
  obtain ⟨a, av, head, ready, a17, a14, a15, a16, frame⟩ :=
    bytePrefixFetched entry policy grants here source count within
  by_cases fifth : s.reg 15#5 = 28#64
  · rw [ite_eq_left fifth] at ready
    obtain ⟨prep, at32⟩ := overflowPrepFetched entry policy ready
    let b := afterWrite a av 2 5#5 16#64
    let bv := afterWriteView av 2 5#5 16#64
    change ReadOnlyCursor call b bv 32 at at32
    obtain ⟨c, guard, chosen⟩ := atOverflow entry policy at32 (by rfl)
    have sameByte : bv.reg 17#5 = byteValue call.memory s := a17
    have next : ReadOnlyCursor call c (branchView bv 17#5 5#5 38 .BGEU)
        (if groupOverflow s call.memory then 70 else 36) := by
      simpa only [groupOverflow, fifth, true_and, sameByte] using chosen
    obtain ⟨t, v, tail, ready', frame', result⟩ :=
      eligibleFetched entry policy next sameByte a14 a15 a16 frame
    refine ⟨t, v, ?_, ready', frame', result⟩
    simpa only [byteGroupEvents, ite_eq_left fifth, sites, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
      (head.append (prep.append (.step guard (.refl _ _)))).append tail
  · rw [ite_eq_right fifth] at ready
    have rejected : ¬groupOverflow s call.memory := fun h => fifth h.1
    have next : ReadOnlyCursor call a av (if groupOverflow s call.memory then 70 else 36) := by
      rwa [ite_eq_right rejected]
    obtain ⟨t, v, tail, ready', frame', result⟩ :=
      eligibleFetched entry policy next a17 a14 a15 a16 frame
    refine ⟨t, v, ?_, ready', frame', result⟩
    simpa only [byteGroupEvents, ite_eq_right fifth, List.append_nil] using head.append tail

end Snappy.ReadLength.RISCV64
