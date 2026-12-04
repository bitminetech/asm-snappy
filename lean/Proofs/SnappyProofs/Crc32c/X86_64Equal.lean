import SnappyProofs.Crc32c.X86_64Expected

namespace Snappy.Crc32c.X86_64

open X86

private theorem read_granted {s : Invocation} (entry : Entry s) {addr : Val}
    (owned : readByteOwned s.cpu addr) : s.grants.read addr := by
  rcases owned with table | descriptor | payload | stack
  · exact entry.table addr table
  · exact entry.descriptor addr descriptor
  · obtain ⟨i, within, loc⟩ := payload
    apply entry.payload addr
    change addr = startWord s.cpu + BitVec.ofNat 64 i at loc
    rw [entry.spanStart] at loc
    exact ⟨i, Nat.lt_of_lt_of_le within entry.spanFits, loc⟩
  · exact entry.stack addr stack

private theorem call_footprint {s final : Invocation} {bytes : ByteArray} {trace : List Event}
    (entry : Entry s) (input : CallInput s.cpu bytes)
    (result : CallResult s.cpu final.cpu bytes trace) : Footprint s final trace := by
  have grant : ∀ e ∈ trace, EventWithin s.cpu e := by
    intro e member
    rw [result.schedule] at member
    exact observed_grants input member
  have execute : ∀ e ∈ trace, Within s.grants.execute e.fetch := by
    intro e member addr touched
    exact entry.code addr ((grant e member).fetch addr touched)
  have reads : ∀ e ∈ trace, ∀ access ∈ e.reads, Within s.grants.read access := by
    intro e member access accessed addr touched
    exact read_granted entry ((grant e member).reads access accessed addr touched)
  have writes : ∀ e ∈ trace, ∀ access ∈ e.writes, Within s.grants.write access := by
    intro e member access accessed addr touched
    have region := (grant e member).writes access accessed addr touched
    apply entry.result addr
    simpa only [outputByte, entry.resultAddress] using region
  refine ⟨?_, execute, reads, writes, ?_, ?_, ?_⟩
  · intro addr outside
    apply memory_frame result
    simpa only [outputByte, entry.resultAddress] using outside
  · intro e seen other foreign addr fetched elsewhere
    exact (foreign addr elsewhere).2.2 (execute e seen addr fetched)
  · intro e seen access used other foreign addr loaded elsewhere
    exact (foreign addr elsewhere).1 (reads e seen access used addr loaded)
  · intro e seen access used other foreign addr stored elsewhere
    exact foreign addr elsewhere (writes e seen access used addr stored)

theorem contract_equal : SnappyProofs.Equal expected := by
  constructor
  · intro s entry
    obtain ⟨bytes, input⟩ := entry.input
    obtain ⟨final, trace, result⟩ := call input
    exact ⟨{s with cpu := final}, trace.length, trace, rfl, rfl, result.path⟩
  · intro s final steps trace entry run
    obtain ⟨bytes, input⟩ := entry.input
    obtain ⟨canonical, projected, result⟩ := call input
    obtain ⟨sameFinal, sameTrace⟩ := run.2.2.deterministic result.path
    subst canonical
    subst projected
    refine ⟨?_, ⟨result.status, ?_⟩, call_footprint entry input result,
      ⟨result.frame, result.pc, result.stack, result.live⟩,
      ⟨result.oracleBits, ?_⟩⟩
    · change steps ≤ 10 * (lengthWord s.cpu).toNat + 13
      rw [run.2.1, result.length, input.extent]
      exact Nat.le_refl _
    · intro contents allowed
      obtain ⟨actual, actualTrace, exactRun⟩ := call allowed
      rw [← entry.resultAddress]
      exact (run.2.2.deterministic exactRun.path).1.symm ▸ exactRun.mem
    · rw [result.oracleCount, input.extent]
  · intro a b af bf ac bc atr btr ae be view ap bp
    obtain ⟨left, leftInput⟩ := ae.input
    obtain ⟨right, rightInput⟩ := be.input
    obtain ⟨actualLeft, traceLeft, lr⟩ := call leftInput
    obtain ⟨actualRight, traceRight, rr⟩ := call rightInput
    have leftTrace := (ap.2.2.deterministic lr.path).2
    have rightTrace := (bp.2.2.deterministic rr.path).2
    have matchTrace : atr = btr := by
      rw [leftTrace, rightTrace, lr.schedule, rr.schedule, public_schedule leftInput rightInput view]
    exact ⟨ap.2.1.trans (congrArg List.length matchTrace) |>.trans bp.2.1.symm, matchTrace⟩
  · intro a b af bf ac bc atr btr ae be fixed ap bp
    obtain ⟨left, leftInput⟩ := ae.input
    obtain ⟨right, rightInput⟩ := be.input
    obtain ⟨actualLeft, traceLeft, lr⟩ := call leftInput
    obtain ⟨actualRight, traceRight, rr⟩ := call rightInput
    obtain ⟨leftFinal, leftTrace⟩ := ap.2.2.deterministic lr.path
    obtain ⟨rightFinal, rightTrace⟩ := bp.2.2.deterministic rr.path
    subst actualLeft
    subst actualRight
    have matchTrace : atr = btr := by
      rw [leftTrace, rightTrace, lr.schedule, rr.schedule, public_schedule leftInput rightInput fixed.view]
    have sameInput := public_inputs leftInput rightInput fixed.view
    have outLeft := frame_output lr.frame
    have outRight := frame_output rr.frame
    refine ⟨ap.2.1.trans (congrArg List.length matchTrace) |>.trans bp.2.1.symm, matchTrace,
      lr.status.trans rr.status.symm, lr.pc.trans (fixed.view.link.trans rr.pc.symm),
      lr.live.trans rr.live.symm, outLeft.trans (fixed.view.dest.trans outRight.symm), ?_⟩
    intro i within
    rw [outLeft, outRight, lr.mem, rr.mem]
    unfold Mem.writeSize
    change (a.cpu.mem.writeN a.cpu.regs.rsi _ 8).read (a.cpu.regs.rsi + BitVec.ofNat 64 i) =
      (b.cpu.mem.writeN b.cpu.regs.rsi _ 8).read (b.cpu.regs.rsi + BitVec.ofNat 64 i)
    rw [write_inside _ _ _ 8 i within (by decide), write_inside _ _ _ 8 i within (by decide), sameInput]

end Snappy.Crc32c.X86_64

theorem X86_64.snappy_crc32c.equal :
    SnappyProofs.Equal Snappy.Crc32c.X86_64.expected :=
  Snappy.Crc32c.X86_64.contract_equal

#print axioms X86_64.snappy_crc32c.equal
