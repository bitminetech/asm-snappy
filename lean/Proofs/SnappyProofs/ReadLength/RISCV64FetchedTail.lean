import SnappyProofs.ReadLength.RISCV64FetchedStraight
import SnappyProofs.ReadLength.RISCV64FetchedBranches

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

set_option maxHeartbeats 8000000

def payloadEvents (base : Addr) (byte : Addr) : List Event :=
  sites base [(36, 4), (40, 4), (44, 4), (48, 4), (52, 4)] ++
    if byte.toNat < 128 then [] else sites base [(56, 2), (58, 2)]

theorem groupTailFetched {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    {m : RegisterMachine} {s : CPU} (here : ReadOnlyCursor call m s 36) :
    ∃ t v, FetchedPath call.call.codeBase (payloadEvents call.call.codeBase (s.reg 17#5)) m t ∧
      ReadOnlyCursor call t v (if (s.reg 17#5).toNat < 128 then 60 else 10) ∧
      v.reg 14#5 = s.reg 14#5 ||| newPayload s ∧ v.reg 16#5 = s.reg 16#5 ∧
      v.reg 15#5 = (if (s.reg 17#5).toNat < 128 then s.reg 15#5 else s.reg 15#5 + 7#64) ∧ groupFrame s v := by
  let value0 := s.reg 17#5 &&& 127#64
  let m1 := afterWrite m s 4 5#5 value0
  let v1 := afterWriteView s 4 5#5 value0
  let value1 := v1.reg 5#5 <<< ((v1.reg 15#5).setWidth 6).toNat
  let m2 := afterWrite m1 v1 4 5#5 value1
  let v2 := afterWriteView v1 4 5#5 value1
  let value2 := v2.reg 14#5 ||| v2.reg 5#5
  let m3 := afterWrite m2 v2 4 14#5 value2
  let v3 := afterWriteView v2 4 14#5 value2
  let a := afterWrite m3 v3 4 6#5 128#64
  let av := afterWriteView v3 4 6#5 128#64
  obtain ⟨first, at52⟩ := combineFetched entry policy here
  change ReadOnlyCursor call a av 52 at at52
  have byte : av.reg 17#5 = s.reg 17#5 := rfl
  have accumulator : av.reg 14#5 = s.reg 14#5 ||| newPayload s := rfl
  obtain ⟨b, branch, decided⟩ := atContinuation entry policy at52 (by rfl)
  rw [byte] at decided
  let bv := branchView av 17#5 6#5 8 .BLTU
  have head := first.append (.step branch (.refl _ _))
  by_cases success : (s.reg 17#5).toNat < 128
  · rw [ite_eq_left success] at decided
    refine ⟨b, bv, ?_, ?_, accumulator, rfl, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
    · simpa only [payloadEvents, sites, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.append_nil, ite_eq_left success] using head
    · rwa [ite_eq_left success]
    · rw [ite_eq_left success]
      rfl
  · rw [ite_eq_right success] at decided
    obtain ⟨tail, final⟩ := retryFetched entry policy decided
    let next := afterWrite b bv 2 15#5 (bv.reg 15#5 + 7#64)
    let nextView := afterWriteView bv 2 15#5 (bv.reg 15#5 + 7#64)
    let t := afterJump next nextView (call.call.codeBase + 10#64)
    let v : CPU := { nextView with pc := call.call.codeBase + 10#64 }
    refine ⟨t, v, ?_, ?_, accumulator, rfl, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
    · simpa only [payloadEvents, sites, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, ite_eq_right success] using head.append tail
    · rwa [ite_eq_right success]
    · rw [ite_eq_right success]
      rfl

end Snappy.ReadLength.RISCV64
