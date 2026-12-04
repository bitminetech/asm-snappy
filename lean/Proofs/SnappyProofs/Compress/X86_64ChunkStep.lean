import SnappyProofs.Compress.X86_64EnterBlock
import SnappyProofs.Compress.X86_64Refuse
import SnappyProofs.Compress.ARM64Budget

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Extent ContainsByte tightOutput callRetirementBound spanBytes
  spanBytes_eq_of_reads spanBytes_append DataTrace KnownAfter ReadHistory cursorExtent tableExtent stackExtent
  outputBase)

set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

def backedgeTrace (p : Placement) : List Access :=
  [.fetch (p.code + 207#64) 2, .retire (p.code + 150#64)]

def chunkTrace (p : Placement) (raw : List Access) : List Access :=
  chunkSetupTrace p ++ raw ++ backedgeTrace p

theorem raw_bound_widen {n : Nat} (fits : n ≤ 65536) :
    callRetirementBound n ≤ callRetirementBound 65536 := by
  unfold callRetirementBound Snappy.CompressBlock.X86_64.bodyRetirementBound Snappy.CompressBlock.X86_64.bodyRoundBound
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ fits) _) (Nat.add_le_add_right fits _)) _) _

def EncoderLayout.borrowed_and_cursor {s : Invocation} {ready : Cpu} {position length written : Nat}
    (_ : EncoderLayout s ready position length written) (known : Val → Prop) : Prop :=
  (∀ a, Borrowed s a → known a) ∧ (∀ a, ContainsByte s.place.localBase 8 a → known a)

theorem EncodedBlock.historyAfterSetup {s : Invocation} {ready finish : Cpu} {position length written : Nat}
    {data : ByteArray} {steps : Nat} {raw : List Access}
    (block : EncodedBlock s ready finish position length written data steps raw)
    (layout : EncoderLayout s ready position length written) {known : Val → Prop}
    (prior : layout.borrowed_and_cursor known) :
    ReadHistory known (chunkTrace s.place raw) := by
  have silent : DataTrace (fun _ => False) (Writable s) (backedgeTrace s.place) := by
    intro access seen
    simp only [backedgeTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl <;> trivial
  have init : ReadHistory known (chunkSetupTrace s.place) :=
    ReadHistory.from_bounds chunk_setup_data (fun _ impossible => impossible.elim)
  have prefixBorrow : ∀ a, Borrowed s a →
      KnownAfter known (chunkCheckTrace s.place.code (s.place.code + 155#64) ++ chunkLimitTrace s.place.code) a :=
    fun a h => .inl (prior.1 a h)
  have prefixCursor : ∀ a, (cursorExtent ready).contains a →
      KnownAfter known (chunkCheckTrace s.place.code (s.place.code + 155#64) ++ chunkLimitTrace s.place.code) a := by
    intro a hit
    have inside : ContainsByte s.place.localBase 8 a := by
      unfold cursorExtent at hit
      rwa [layout.cursor] at hit
    exact .inl (prior.2 a inside)
  have rawHistory := layout.args_history prefixBorrow prefixCursor block.reads
  rw [KnownAfter.append, ← chunkSetupTrace] at rawHistory
  unfold chunkTrace
  rw [List.append_assoc]
  exact init.append (rawHistory.append (ReadHistory.from_bounds silent (fun _ impossible => impossible.elim)))

theorem EncodedBlock.actual_frame {s : Invocation} {ready finish : Cpu} {position length written : Nat}
    {data : ByteArray} {steps : Nat} {raw : List Access}
    (block : EncodedBlock s ready finish position length written data steps raw)
    (layout : EncoderLayout s ready position length written) {address : Val}
    (outsideStack : ¬s.place.workingStack.contains address)
    (outsideTable : ¬s.place.table.contains address)
    (outsideOutput : ¬ContainsByte (s.place.bodyAt written) data.size address) :
    finish.mem.read address = ready.mem.read address := by
  apply block.unchanged
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [layout.output]
    exact outsideOutput
  · rw [layout.table_slice]
    exact outsideTable
  · exact fun hit => outsideStack (layout.cursor_work hit)
  · exact fun hit => outsideStack (layout.stack_work hit)

theorem prefix_blocks_no_overlap {s : Invocation} (entry : Entry s)
    {written amount : Nat} (capacity : 24 + written + amount ≤ s.place.outputCapacity) {a : Val}
    (prior : ContainsByte s.place.body written a) :
    ¬ContainsByte (s.place.bodyAt written) amount a := by
  have user := entry.mapped s.place.output (by simp)
  have left : (slice s.place.output 24 written).contains a := prior
  have rightSize : 24 + written + amount ≤ s.place.output.width :=
    Nat.le_trans capacity (Nat.le_max_left _ _)
  exact slice_disjoint (start := 24) (next := 24 + written) rightSize user (Nat.le_refl _) _ left

theorem encoded_preserves_prefix {s : Invocation} (entry : Entry s)
    {cpu prep ready finish : Cpu} {position : Nat} {elements : List UInt8}
    (start : BlockStart s cpu prep ready position elements)
    {bytes : ByteArray} {steps : Nat} {raw : List Access}
    (result : EncodedBlock s ready finish position (chunkSize s.place position)
      (producedBytes s.place elements).length bytes steps raw)
    (capacity : 24 + (producedBytes s.place elements).length + bytes.size ≤ s.place.outputCapacity) :
    spanBytes finish.mem s.place.body (producedBytes s.place elements).length =
      spanBytes cpu.mem s.place.body (producedBytes s.place elements).length := by
  apply spanBytes_eq_of_reads
  intro i inside
  let a := s.place.body + BitVec.ofNat 64 i
  have prior : ContainsByte s.place.body (producedBytes s.place elements).length a := ⟨i, inside, rfl⟩
  have target := body_extent (p := s.place) (written := 0) (size := (producedBytes s.place elements).length)
    (by omega) (by simpa [Placement.bodyAt, Placement.body] using prior)
  obtain ⟨stack, table⟩ := entry.output_away_from_work start.layout.scratchBound target
  have before := start.args.unchanged_away start.regs.sp stack
  exact (result.actual_frame start.layout stack table (prefix_blocks_no_overlap entry capacity prior)).trans
    (before.trans (congrArg (fun mem => mem.read a) start.beforeMemory))

structure ChunkTransition (s : Invocation) (before next : Cpu) (position : Nat)
    (elements : List UInt8) (data : ByteArray) (steps : Nat) (trace : List Access) where
  prep : Cpu
  ready : Cpu
  after : Cpu
  rawCount : Nat
  rawTrace : List Access
  start : BlockStart s before prep ready position elements
  encoded : EncodedBlock s ready after position (chunkSize s.place position)
    (producedBytes s.place elements).length data rawCount rawTrace
  path : Path s.place.code before next steps trace
  timeline : trace = chunkTrace s.place rawTrace
  budget : steps ≤ 16 + callRetirementBound 65536
  nextState : LoopState s next (position + chunkSize s.place position) (elements ++ data.toList)
  scope : DataTrace (fun a => Borrowed s a ∨ Writable s a) (Writable s) trace
  history : ∀ known, start.layout.borrowed_and_cursor known → ReadHistory known trace

theorem replay_one_chunk {s : Invocation} {cpu : Cpu} {position : Nat} {elements : List UInt8}
    (entry : Entry s) (state : LoopState s cpu position elements) (more : position < s.place.input.size)
    (scratch : 32776 ≤ s.place.scratchCapacity) (capacity : s.place.required ≤ s.place.outputCapacity) :
    ∃ next bytes steps trace, Nonempty (ChunkTransition s cpu next position elements bytes steps trace) := by
  obtain ⟨prep, ready, beginning, openCall⟩ := prepare_chunk entry state more scratch capacity
  obtain ⟨after, data, n, log, linked, block⟩ := openCall.layout.invoke entry openCall.input
  let next := after.setRip (s.place.code + 150#64)
  let newPosition := position + chunkSize s.place position
  let newElements := elements ++ data.toList
  have used : (producedBytes s.place newElements).length =
      (producedBytes s.place elements).length + data.size := by
    simp [producedBytes, newElements, EthLib.Base.toList_eq_data_toList, ByteArray.size_data, Nat.add_assoc]
  have outputRoom := openCall.layout.outputBound
  have small : data.size ≤ tightOutput (chunkSize s.place position) := by
    have actual := block.tight
    unfold tightOutput
    omega
  have newCap : 24 + (producedBytes s.place newElements).length ≤ s.place.outputCapacity := by
    rw [used]
    omega
  have nBound : newPosition ≤ s.place.input.size := chunk_fits state.processed
  have priorBound := state.bound
  rw [ite_eq_left more] at priorBound
  have newBound : (producedBytes s.place newElements).length ≤
      if newPosition < s.place.input.size then intermediateBudget newPosition else SnappyReference.blockBound s.place.input.size := by
    rw [used]
    split
    · rename_i continues
      have full : chunkSize s.place position = 65536 := by unfold newPosition at continues; unfold chunkSize at continues ⊢; omega
      have written := block.tight
      rw [full] at written
      unfold newPosition
      rw [full]
      exact Snappy.Compress.ARM64.full_chunk_preserves_budget priorBound written
    · rename_i done
      have exactInput : position + chunkSize s.place position = s.place.input.size := by
        change newPosition = _
        omega
      exact Snappy.Compress.ARM64.final_wrapper_size exactInput priorBound block.tight
  have afterRegs := openCall.args.restoredRegs openCall.regs openCall.size more block.restores
  have finalCursor : next.mem.readSize .q s.place.localBase =
      s.place.bodyAt (producedBytes s.place newElements).length := by
    change after.mem.readSize .q s.place.localBase = _
    rw [block.cursor, used]
    exact body_add _ _
  have newOutputCapacity : 24 + (producedBytes s.place elements).length + data.size ≤ s.place.outputCapacity := by
    rw [used] at newCap
    omega
  have contents : spanBytes next.mem s.place.body (producedBytes s.place newElements).length =
      producedBytes s.place newElements := by
    change spanBytes after.mem s.place.body _ = _
    rw [used, spanBytes_append, encoded_preserves_prefix entry openCall block newOutputCapacity,
      state.contents, body_starts, Placement.bodyAt, block.output]
    simp only [producedBytes, newElements, List.append_assoc]
  have decoded : Chunks (inputPrefix s.place newPosition) newElements := by
    rw [← inputPrefix_next (s := s) (position := position) (length := chunkSize s.place position)]
    exact state.young.snoc block.encoding
  have memory : ∀ a, ¬Changed s.place (producedBytes s.place newElements).length a →
      next.mem.read a = (savedMemory s).read a := by
    intro address outside
    have stack : ¬s.place.workingStack.contains address := fun h => outside (.inl h)
    have table : ¬s.place.table.contains address := fun h => outside (.inr (.inl h))
    have region : ¬ContainsByte (s.place.bodyAt (producedBytes s.place elements).length) data.size address := by
      intro hit
      apply outside
      apply Or.inr
      apply Or.inr
      rw [used]
      have shifted : s.place.bodyAt (producedBytes s.place elements).length =
          s.place.body + BitVec.ofNat 64 (producedBytes s.place elements).length := (body_starts _).symm
      rw [shifted] at hit
      exact hit.shiftInto (Nat.le_refl _)
    have previous : ¬Changed s.place (producedBytes s.place elements).length address :=
      fun hit => outside (Changed.mono (by rw [used]; omega) hit)
    calc
      next.mem.read address = ready.mem.read address := block.actual_frame openCall.layout stack table region
      _ = prep.mem.read address := openCall.args.unchanged_away openCall.regs.sp stack
      _ = cpu.mem.read address := congrArg (fun mem => mem.read address) openCall.beforeMemory
      _ = (savedMemory s).read address := state.memory address previous
  have nextRegs : LoopRegs s.place next newPosition :=
    ⟨afterRegs.sp, afterRegs.source, afterRegs.count, afterRegs.scratch, afterRegs.target, afterRegs.processed⟩
  have nextState : LoopState s next newPosition newElements :=
    ⟨rfl, block.live, nextRegs, finalCursor, contents, decoded, nBound, newBound, newCap, memory⟩
  have back : Path s.place.code after next 1 (backedgeTrace s.place) :=
    replay_backedge (nextState.image entry scratch) block.live block.pc (entry.wrapper_target (i := 150) (by decide))
  have cost := block.cost
  have maxCall : callRetirementBound (chunkSize s.place position) ≤ callRetirementBound 65536 :=
    raw_bound_widen (Nat.min_le_right _ _)
  have silent : DataTrace (fun a => Borrowed s a ∨ Writable s a) (Writable s) (backedgeTrace s.place) := by
    intro seen member
    simp only [backedgeTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> trivial
  refine ⟨next, data, 15 + n + 1, chunkTrace s.place log,
    ⟨⟨prep, ready, after, n, log, openCall, block, (beginning.append linked).append back, rfl, by omega,
      nextState, ?_, fun _ known => block.historyAfterSetup openCall.layout known⟩⟩⟩
  simpa [chunkTrace, List.append_assoc] using
    ((chunk_setup_data (s := s)).weaken (fun _ no => no.elim) (fun _ x => x)).append
      ((openCall.layout.accessWithin block.granted).append silent)

end Snappy.Compress.X86_64
