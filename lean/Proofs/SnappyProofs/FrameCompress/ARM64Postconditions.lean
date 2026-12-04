import SnappyProofs.FrameCompress.ARM64Callable
import SnappyProofs.FrameCompress.ARM64Runtime

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (stackRegisters)

def withCpu (s : Invocation) (cpu : State) : Invocation := ⟨s.place, cpu⟩

theorem InvocationResult.reference {s : Invocation} {t : State}
    (entry : Entry s) (result : InvocationResult s t) : reference s (withCpu s t) := by
  rcases result.result with refused | success
  · exact .inl ⟨refused.1, refused.2.1⟩
  · obtain ⟨enough, ok, stream, valid, offset, count, content⟩ := success
    have permitted : 24 + SnappyReference.frameBound s.place.input.size ≤ s.place.outputCapacity :=
      Nat.le_of_not_gt (fun small => enough (.inr small))
    have fits : stream.length ≤ SnappyReference.frameBound s.place.input.size := by
      have bound := valid.1
      rw [List.size_toByteArray] at bound
      exact bound
    have nonwrapping : stream.length < 2 ^ 64 :=
      Nat.lt_of_le_of_lt fits (frame_bound_fits entry.input_size)
    have size : bodySize (withCpu s t) = stream.length := by
      change (t.mem.read64 (targetOffset s.place 16)).toNat = stream.length
      rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nonwrapping]
    have list : bodyBytes (withCpu s t) = stream := by
      apply List.ext_getElem
      · simpa [bodyBytes] using size
      · intro i within bound
        have payload := content i bound
        apply UInt8.eq_iff_toBitVec_eq.mpr
        simp only [bodyBytes, List.getElem_ofFn]
        change (UInt8.ofBitVec (t.mem.read8 (s.place.target.base + 24#64 + BitVec.ofNat 64 i))).toBitVec =
          stream[i].toBitVec
        rw [UInt8.toBitVec_ofBitVec]
        change _ = _
        have address : s.place.target.base + 24#64 + BitVec.ofNat 64 i = targetOffset s.place (24 + i) := by
          rw [targetOffset, BitVec.ofNat_add, BitVec.add_assoc]
        rw [address]
        exact payload
    exact .inr ⟨enough, ok, offset, by rw [size]; omega, by rw [list]; exact valid⟩

private theorem reg_loc (i : BitVec 5) (below : 19 ≤ i.toNat) (above : i.toNat ≤ 30) :
    ∃ j : Fin stackRegisters.length, stackRegisters[j] = .gpr i := by
  have values : i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨
      i.toNat = 24 ∨ i.toNat = 25 ∨ i.toNat = 26 ∨ i.toNat = 27 ∨ i.toNat = 28 ∨ i.toNat = 29 ∨ i.toNat = 30 := by
    omega
  rcases values with a | a | a | a | a | a | a | a | a | a | a | a
  all_goals first
    | exact ⟨⟨0, by decide⟩, congrArg Reg.gpr (BitVec.eq_of_toNat_eq a.symm)⟩
    | exact ⟨⟨1, by decide⟩, congrArg Reg.gpr (BitVec.eq_of_toNat_eq a.symm)⟩
    | exact ⟨⟨2, by decide⟩, congrArg Reg.gpr (BitVec.eq_of_toNat_eq a.symm)⟩
    | exact ⟨⟨3, by decide⟩, congrArg Reg.gpr (BitVec.eq_of_toNat_eq a.symm)⟩
    | exact ⟨⟨4, by decide⟩, congrArg Reg.gpr (BitVec.eq_of_toNat_eq a.symm)⟩
    | exact ⟨⟨5, by decide⟩, congrArg Reg.gpr (BitVec.eq_of_toNat_eq a.symm)⟩
    | exact ⟨⟨6, by decide⟩, congrArg Reg.gpr (BitVec.eq_of_toNat_eq a.symm)⟩
    | exact ⟨⟨7, by decide⟩, congrArg Reg.gpr (BitVec.eq_of_toNat_eq a.symm)⟩
    | exact ⟨⟨8, by decide⟩, congrArg Reg.gpr (BitVec.eq_of_toNat_eq a.symm)⟩
    | exact ⟨⟨9, by decide⟩, congrArg Reg.gpr (BitVec.eq_of_toNat_eq a.symm)⟩
    | exact ⟨⟨10, by decide⟩, congrArg Reg.gpr (BitVec.eq_of_toNat_eq a.symm)⟩
    | exact ⟨⟨11, by decide⟩, congrArg Reg.gpr (BitVec.eq_of_toNat_eq a.symm)⟩

theorem InvocationResult.abi {s : Invocation} {t : State} {count : Nat}
    {trace : List Snappy.UncompressBlock.ARM64.Access}
    (path : MachinePath s.place.code count trace s.cpu t) (result : InvocationResult s t) :
    abi s (withCpu s t) := by
  refine ⟨result.ret, result.sp, result.live, path.runtime, ?_⟩
  intro i below above
  obtain ⟨j, which⟩ := reg_loc i below above
  have h := result.saved j
  rwa [which] at h

theorem InvocationResult.refusedEffects {s : Invocation} {t : State}
    (result : InvocationResult s t) (small : capacityRefused s)
    (a : Addr) (outside : ¬regionByte (frameRegion s) a) : t.mem.cells a = s.cpu.mem.cells a := by
  rcases result.result with refused | success
  · rw [refused.2.2, Snappy.GetUncompressedLength.ARM64.prelude_stack_stores]
    apply Snappy.GetUncompressedLength.ARM64.stored_stack_cells_outside
    intro row member i within equals
    obtain ⟨bound, aligned⟩ := Snappy.GetUncompressedLength.ARM64.stackStores_aligned s.cpu row member
    apply outside
    refine ⟨row.1 + i, by change row.1 + i < 128; omega, ?_⟩
    simpa only [frameRegion, stackFloor, Snappy.GetUncompressedLength.ARM64.stackBase,
      BitVec.ofNat_add, ← BitVec.add_assoc] using equals
  · exact (success.1 small).elim

end Snappy.FrameCompress.ARM64
