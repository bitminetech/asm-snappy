import SnappyProofs.ReadLength.RISCV64FetchedLoop
import SnappyProofs.ReadLength.RISCV64FetchedPublish
import SnappyProofs.ReadLength.RISCV64Deterministic

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

set_option maxHeartbeats 18000000

private theorem reviewedOK :
    (66, .compressed 0x4501#16, .C_LI (0, .Regidx 10)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 22 < reviewedSites.length)

private theorem reviewedOKReturn :
    (68, .compressed 0x8082#16, .C_JR (.Regidx 1)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 23 < reviewedSites.length)

private theorem reviewedRefuse :
    (70, .compressed 0x4509#16, .C_LI (2, .Regidx 10)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 24 < reviewedSites.length)

private theorem reviewedRefuseReturn :
    (72, .compressed 0x8082#16, .C_JR (.Regidx 1)) ∈ reviewedSites :=
  List.getElem_mem (l := reviewedSites) (by decide +kernel : 25 < reviewedSites.length)

def MemoryOutside (call : CallState) (final : RegisterMachine) : Prop :=
  ∀ a : Addr, ¬call.call.output.contains a 1 →
    final.mem.get? a.toNat = call.machine.mem.get? a.toNat

/-- Actual memory fetches, Sail decode/execute, and the caller's memory
grants validate every step of the arbitrary-input invocation. -/
theorem invocationFetched (s : CallState) (entry : Entry s) (grants : AccessGrants s)
    (policy : WritableFetchGrants s) :
    ∃ finish v, FetchedPath s.call.codeBase (invocationTrace s) s.machine finish ∧
      RegistersAgree finish v ∧ v.pc = s.view.reg 1#5 ∧ RegisterFrame s.view v ∧
      SystemRegistersAgree s.machine finish ∧ MemoryOutside s finish ∧
      decodedReference s finish v := by
  have readPolicy := policy.readOnly entry
  obtain ⟨a, av, initial, regs, ram, mem, env, pc, source, count, value, shift, cursor, output, ra, frame⟩ :=
    prologueFetched s entry grants readPolicy
  have ready : ReadOnlyCursor s a av 10 := ⟨regs, pc, mem, env, frame⟩
  have input : loopInput av s.memory 0 s.call.bytes := by
    refine ⟨by rw [cursor]; rfl, by rw [count, Nat.zero_add], ?_⟩
    intro i b present
    rw [source, Nat.zero_add]
    exact (entry.inputGrant i b present).2
  obtain ⟨b, bv, body, reached, preserved, result⟩ :=
    loopFetched entry readPolicy grants 5 a av 0 s.call.bytes ready (by decide) (by decide)
      input source count (by rw [shift]; rfl) (by rw [value]; decide)
  have head := initial.append body
  have returnAddress : bv.reg 1#5 = s.view.reg 1#5 := preserved.2.2.2.trans ra
  have alignedReturn : (bv.reg 1#5).toNat % 2 = 0 := returnAddress.symm ▸ entry.returnAlign
  have outputAddr : bv.reg 11#5 = s.call.output.base := preserved.2.2.1.trans output
  have raw : b.mem = s.machine.mem := reached.memory
  unfold loopResult at result
  unfold loopTarget at reached
  rw [value] at result reached
  change (match Snappy.ReadLength.scan 5 0 s.call.bytes with
    | none => bv.pc = s.call.codeBase + 70#64
    | some (n, suffix) => bv.pc = s.call.codeBase + 60#64 ∧
      (bv.reg 14#5).toNat = n ∧ (bv.reg 16#5).toNat = 0 + (s.call.bytes.length - suffix.length)) at result
  change ReadOnlyCursor s b bv
    (if (Snappy.ReadLength.scan 5 0 s.call.bytes).isSome then 60 else 70) at reached
  unfold invocationTrace expectedTrace decodedReference
  rw [← Snappy.ReadLength.scan_result]
  cases ref : Snappy.ReadLength.scan 5 0 s.call.bytes with
  | none =>
    simp only [ref, Option.isSome_none, Bool.false_eq_true, ite_false] at reached
    obtain ⟨z, v, tail, zr, zm, ze, returned, code, abi⟩ :=
      statusFetched entry policy (LoadedCursor.ofReadOnly entry reached) 2 reviewedRefuse
        reviewedRefuseReturn (by decide) (by decide) alignedReturn
    refine ⟨z, v, ?_, zr, returned.trans returnAddress, abi, ze, ?_, ?_⟩
    · simpa only [ref, Option.map_none, Option.isSome_none, epilogue, Bool.false_eq_true, ite_false]
        using head.append tail
    · intro a _
      rw [zm, raw]
    · exact ⟨code, zm.trans raw⟩
  | some pair =>
    obtain ⟨value, suffix⟩ := pair
    simp only [ref, Nat.zero_add] at result
    simp only [ref, Option.isSome_some, ite_true] at reached
    obtain ⟨_, readValue, readCount⟩ := result
    have valueWord : bv.reg 14#5 = BitVec.ofNat 64 value := by
      rw [← readValue, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have countWord : bv.reg 16#5 = BitVec.ofNat 64 (s.call.bytes.length - suffix.length) := by
      rw [← readCount, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    obtain ⟨out, stores, outReady, outsideStores⟩ :=
      publishFetched entry policy grants (LoadedCursor.ofReadOnly entry reached) outputAddr
    obtain ⟨z, v, tail, zr, zm, ze, returned, code, abi⟩ :=
      statusFetched entry policy outReady 0 reviewedOK reviewedOKReturn (by decide) (by decide) alignedReturn
    change v.pc = bv.reg 1#5 at returned
    refine ⟨z, v, ?_, zr, returned.trans returnAddress, abi, ze, ?_, ?_⟩
    · simpa only [ref, Option.map_some, Option.isSome_some, epilogue, ite_true, List.append_assoc,
        List.cons_append, List.nil_append] using (head.append stores).append tail
    · intro a disjoint
      have size := entry.outputSize
      have side : a.toNat < s.call.output.base.toNat ∨ s.call.output.base.toNat + 16 ≤ a.toNat := by
        unfold Region.contains at disjoint
        omega
      rw [zm, outsideStores a.toNat side, raw]
    · refine ⟨code, ?_⟩
      have ram := outReady.ram
      rw [valueWord, countWord] at ram
      intro a mapped
      rw [zm]
      exact ram a mapped

end Snappy.ReadLength.RISCV64
