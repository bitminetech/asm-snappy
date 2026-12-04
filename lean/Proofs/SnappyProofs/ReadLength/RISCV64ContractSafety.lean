import SnappyProofs.ReadLength.RISCV64Expected

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar

theorem callerOutside {s : CallState} (entry : Entry s) :
    Outside s.call.codeBase (s.view.reg 1#5) := by
  intro site known same
  have fits := siteFits _ (reviewedEncoding known)
  change site.1 + site.2.1.width ≤ 74 at fits
  have positive : 0 < site.2.1.width := by cases site.2.1 <;> simp [Encoding.width]
  have belongs := containsOffset entry.codeValid (offset := site.1) (width := 1)
    (by change site.1 + 1 ≤ 76; omega) (by decide)
  exact entry.returnOutside (same.symm ▸ belongs)

private theorem byteInRegion {region : Region} (valid : region.valid)
    {address : Addr} {width index : Nat} (allowed : region.contains address width) (within : index < width) :
    region.contains (address + BitVec.ofNat 64 index) 1 := by
  unfold Region.valid at valid
  obtain ⟨lower, upper⟩ := allowed
  have bounded : address.toNat + index < 2 ^ 64 := by omega
  unfold Region.contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : index < 2 ^ 64),
    Nat.mod_eq_of_lt bounded]
  omega

theorem traceNonconflict {s : CallState} (entry : Entry s) :
    ∀ access ∈ (invocationTrace s).flatten,
      ∀ other, PermittedConcurrentAccess s other → ¬conflicts access other := by
  intro access belongs other concurrent conflict
  obtain ⟨e, event, item⟩ := List.mem_flatten.mp belongs
  have owned := invocationTrace_safe entry e event access item
  obtain ⟨i, iSmall, j, jSmall, same, writes⟩ := conflict
  have allowed := concurrent j jSmall
  rw [← same] at allowed
  cases kind : access.kind with
  | fetch =>
    have code : s.call.executable.contains access.address access.size := by
      simpa only [permitted, kind] using owned
    have otherWrite : other.kind = .write := by
      rcases writes with bad | ok
      · rw [kind] at bad; cases bad
      · exact ok
    exact (allowed.2 otherWrite).2.2 (byteInRegion entry.codeValid code iSmall)
  | read =>
    have ownedRead : s.call.descriptor.contains access.address access.size ∨
        s.call.input.contains access.address access.size := by
      simpa only [permitted, kind] using owned
    have otherWrite : other.kind = .write := by
      rcases writes with bad | ok
      · rw [kind] at bad; cases bad
      · exact ok
    rcases ownedRead with span | input
    · exact (allowed.2 otherWrite).1 (byteInRegion entry.descriptorValid span iSmall)
    · exact (allowed.2 otherWrite).2.1 (byteInRegion entry.inputValid input iSmall)
  | write =>
    have record : s.call.output.contains access.address access.size := by
      simpa only [permitted, kind] using owned
    exact allowed.1 (byteInRegion entry.outputValid record iSmall)

end Snappy.ReadLength.RISCV64
