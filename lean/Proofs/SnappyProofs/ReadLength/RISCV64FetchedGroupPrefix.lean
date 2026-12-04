import SnappyProofs.ReadLength.RISCV64FetchedByte
import SnappyProofs.ReadLength.RISCV64FetchedStraight
import SnappyProofs.ReadLength.RISCV64FetchedBranches

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

set_option maxHeartbeats 8000000

def groupPrefixEvents (base address : Addr) : List Event :=
  [site base 10 4, site base 14 4, site base 18 4 [⟨.read, address, 1⟩],
    site base 22 2, site base 24 2, site base 26 4]

theorem bytePrefixFetched {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    (grants : AccessGrants call) {m : RegisterMachine} {s : CPU}
    (here : ReadOnlyCursor call m s 10) (source : s.reg 12#5 = call.call.input.base)
    (count : (s.reg 13#5).toNat = call.call.bytes.length)
    (within : (s.reg 16#5).toNat < call.call.bytes.length) :
    ∃ t v, FetchedPath call.call.codeBase (groupPrefixEvents call.call.codeBase (byteAddress s)) m t ∧
      ReadOnlyCursor call t v (if s.reg 15#5 = 28#64 then 30 else 36) ∧
      v.reg 17#5 = byteValue call.memory s ∧ v.reg 14#5 = s.reg 14#5 ∧
      v.reg 15#5 = s.reg 15#5 ∧ v.reg 16#5 = s.reg 16#5 + 1#64 ∧ groupFrame s v := by
  have canRead : (s.reg 16#5).toNat < (s.reg 13#5).toNat := by rwa [count]
  obtain ⟨a, first, checked⟩ := atBounds entry policy here
  let av := branchView s 16#5 13#5 60 .BGEU
  rw [ite_eq_left canRead] at checked
  have avSource : av.reg 12#5 = call.call.input.base := source
  have avWithin : (av.reg 16#5).toNat < call.call.bytes.length := within
  obtain ⟨read, loaded⟩ := byteFetched entry policy checked grants avSource avWithin
  let b := afterWrite (addressState a av) (addressView av) 4 17#5 (byteValue call.memory av)
  let bv := afterWriteView (addressView av) 4 17#5 (byteValue call.memory av)
  change ReadOnlyCursor call b bv 22 at loaded
  obtain ⟨bump, prepared⟩ := bumpFetched entry policy loaded
  let c0 := afterWrite b bv 2 16#5 (bv.reg 16#5 + 1#64)
  let cv0 := afterWriteView bv 2 16#5 (bv.reg 16#5 + 1#64)
  let c := afterWrite c0 cv0 2 5#5 28#64
  let cv := afterWriteView cv0 2 5#5 28#64
  change ReadOnlyCursor call c cv 26 at prepared
  obtain ⟨d, test, selected⟩ := atFifth entry policy prepared (by rfl)
  have sameShift : cv.reg 15#5 = s.reg 15#5 := rfl
  rw [sameShift] at selected
  let dv := branchView cv 15#5 5#5 10 .BNE
  have head := FetchedPath.step first (.refl _ _)
  have full := ((head.append read).append bump).append (FetchedPath.step test (.refl _ _))
  refine ⟨d, dv, ?_, selected, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
  exact full

end Snappy.ReadLength.RISCV64
