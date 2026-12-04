import SnappyProofs.Crc32c.RISCV64Expected

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

private theorem realized {s final : Invocation} {steps : Nat} {trace : List Event} {bytes : ByteArray}
    (input : CallInput s.machine s.memory s.cpu bytes) (run : Runs s final steps trace) :
    ∃ cpu, CallResult s.machine final.machine s.memory s.cpu cpu bytes ∧
      steps = 11 * bytes.size + 22 ∧ trace = schedule s.memory s.cpu bytes := by
  obtain ⟨after, cpu, result⟩ := call input
  obtain ⟨_, path, completed, count, observed⟩ := run
  obtain ⟨finalEq, pathEq⟩ := completed.deterministic (complete_linked result.runs)
  rw [finalEq]
  rw [pathEq] at count observed
  exact ⟨cpu, result, count.trans (linked_length _), observed.trans result.trace⟩

private theorem status {m after : RegisterMachine} {memory : Memory} {s final : CPU} {bytes : ByteArray}
    (result : CallResult m after memory s final bytes) : readGpr after 10 = some 0 := by
  have observed := result.regs.gprs 10
  rw [result.status] at observed
  exact observed

private theorem link {m after : RegisterMachine} {memory : Memory} {s final : CPU} {bytes : ByteArray}
    (result : CallResult m after memory s final bytes) : after.regs.get? .PC = some (s.reg 1) :=
  result.regs.pc.trans (congrArg some result.pc)

private theorem outside {p q : Addr → Prop} {a b : Addr × Nat}
    (left : Within p a) (right : Within q b) (separate : ∀ x, p x → q x → False) :
    DisjointAccess a b := by
  intro i il j jl same
  exact separate _ (left i il) (same ▸ right j jl)

private theorem trace_pair {a b af bf : Invocation} {i j : Nat} {x y : List Event}
    (l : Entry a) (r : Entry b) (view : PublicEq a.memory b.memory a.cpu b.cpu)
    (ar : Runs a af i x) (br : Runs b bf j y) : i = j ∧ x = y := by
  obtain ⟨lb, li⟩ := l.data
  obtain ⟨rb, ri⟩ := r.data
  obtain ⟨_, _, liSteps, liTrace⟩ := realized li ar
  obtain ⟨_, _, riSteps, riTrace⟩ := realized ri br
  constructor
  · rw [liSteps, riSteps, inputs_equal li ri view]
  · exact liTrace.trans ((schedule_equal li ri view).trans riTrace.symm)

set_option maxHeartbeats 3000000 in
theorem _root_.RISCV64.snappy_crc32c.equal : SnappyProofs.Equal expected := by
  constructor
  · intro start entry
    obtain ⟨bytes, input⟩ := entry.data
    obtain ⟨after, cpu, result⟩ := call input
    exact ⟨{start with machine := after}, _, _, rfl, _, complete_linked result.runs, rfl, rfl⟩
  · intro start final steps trace entry run
    obtain ⟨bytes, input⟩ := entry.data
    obtain ⟨cpu, result, count, observed⟩ := realized input run
    have fetch : ∀ event ∈ trace, ∀ access ∈ event.fetch, Within start.grants.execute access := by
      intro event member access used i length
      rw [observed] at member
      exact entry.execute _ ((observed_owned input member).fetch access used i length)
    have reads : ∀ event ∈ trace, ∀ access ∈ event.reads, Within start.grants.read access := by
      intro event member access used i length
      rw [observed] at member
      rcases (observed_owned input member).reads access used i length with desc | source | table
      · exact entry.descriptor _ desc
      · apply entry.input
        rw [← entry.source]
        obtain ⟨j, within, atByte⟩ := source
        exact ⟨j, Nat.lt_of_lt_of_le within entry.fits, atByte⟩
      · exact entry.table _ table
    have writes : ∀ event ∈ trace, ∀ access ∈ event.writes, Within start.grants.write access := by
      intro event member access used i length
      rw [observed] at member
      apply entry.result
      rw [← entry.dest]
      exact (observed_owned input member).writes access used i length
    refine ⟨?_, ⟨status result, ?_⟩, ⟨?_, fetch, reads, writes, ?_, ?_, ?_⟩,
      ⟨link result, ?_⟩, result.sys⟩
    · rw [count, input.extent]
      exact Nat.le_refl _
    · intro other otherInput
      obtain ⟨_, otherResult, _, _⟩ := realized otherInput run
      rw [otherResult.mem, entry.dest]
    · intro addr disjoint
      rw [result.mem, entry.dest]
      apply putByteList_lookup_outside
      intro pair member
      rw [storeBytes, List.mem_ofFn] at member
      obtain ⟨i, rfl⟩ := member
      exact disjoint i.val i.isLt
    · intro ev evMem ac acMem other independent
      exact outside (fetch ev evMem ac acMem) independent (fun _ owned foreign => foreign.2.2 owned)
    · intro ev evMem ac acMem other independent
      exact outside (reads ev evMem ac acMem) independent (fun _ owned foreign => foreign.1 owned)
    · intro ev evMem ac acMem other independent
      exact outside (writes ev evMem ac acMem) independent (fun _ owned foreign => foreign owned)
    · intro r five six ten twelve thirteen fourteen fifteen sixteen
      exact (result.regs.gprs r).trans
        (congrArg some (result.kept r five six ten twelve thirteen fourteen fifteen sixteen))
  · intro left right lf rf i j x y a b view lr rr
    exact trace_pair a b view lr rr
  · intro left right lf rf i j x y a b fixed lr rr
    obtain ⟨li, ri⟩ := trace_pair a b fixed.view lr rr
    obtain ⟨lb, lin⟩ := a.data
    obtain ⟨rb, rin⟩ := b.data
    obtain ⟨_, lResult, _, _⟩ := realized lin lr
    obtain ⟨_, rResult, _, _⟩ := realized rin rr
    have dest := a.dest.symm.trans (fixed.view.output.trans b.dest)
    have leftOutput : lf.output = left.output := by
      have metadata := congrArg Invocation.output lr.1
      exact metadata
    have rightOutput : rf.output = right.output := by
      have metadata := congrArg Invocation.output rr.1
      exact metadata
    refine ⟨li, ri, (status lResult).trans (status rResult).symm,
      (link lResult).trans ((congrArg some fixed.view.link).trans (link rResult).symm),
      leftOutput.trans (dest.trans rightOutput.symm), ?_⟩
    intro offset within
    rw [leftOutput, rightOutput, lResult.mem, rResult.mem, a.dest, b.dest, dest, inputs_equal lin rin fixed.view]
    apply putByteList_agrees_at_store
    refine ⟨(maskedOutput rb).extractLsb' (8 * offset) 8, ?_⟩
    rw [storeBytes, List.mem_ofFn]
    exact ⟨⟨offset, within⟩, rfl⟩

end Snappy.Crc32c.RISCV64
