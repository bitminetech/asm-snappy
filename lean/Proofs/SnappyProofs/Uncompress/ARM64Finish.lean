import SnappyProofs.Uncompress.ARM64BlockReturn

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (epilogue epilogue_unchanged_fields StackSaved StackReadable)
open Snappy.UncompressBlock.ARM64 (ByteView)
open SnappyProofs.ARM64Memory

def decoderDispatch (base : Addr) (state : State) : State :=
  state.setPC (if state.readReg64 .x0 = 0#64 then base + 128#64 else restoreEntry base)

private theorem aligned_body {s : Invocation} {state : State} (entry : Entry s)
    (stack : state.sp = (frameRegion s).base) : state.spAligned = true := by
  rw [State.spAligned, stack]
  have frame : (frameRegion s).base &&& 15#64 = 0#64 := initial_frame_aligned entry
  rw [frame]
  rfl

theorem finish_wrapper_shape {s : Invocation} {body : State} (entry : Entry s)
    (stack : body.sp = (frameRegion s).base)
    (pc : body.pc = restoreEntry s.cpu.pc) (running : body.status = .Running)
    (image : Loaded s.cpu.pc body.mem) (granted : StackReadable body.mem body.sp)
    (stored : StackSaved s.cpu body.mem) :
    Shaped s.cpu.pc (callerAddresses s) [38, 39, 40, 41, 42, 43, 44] body (epilogue body) ∧ FinalABI s (epilogue body) := by
  have ran := replay_epilogue_shape (view := callerAddresses s) image running pc (aligned_body entry stack) granted stack
  exact ⟨ran, restore_saved stack stored⟩

theorem finish_wrapper {s : Invocation} {body : State} (entry : Entry s)
    (stack : body.sp = (frameRegion s).base)
    (pc : body.pc = restoreEntry s.cpu.pc) (running : body.status = .Running)
    (image : Loaded s.cpu.pc body.mem) (granted : StackReadable body.mem body.sp)
    (stored : StackSaved s.cpu body.mem) :
    ∃ trace, WrapperSteps s.cpu.pc 7 trace body (epilogue body) ∧ FinalABI s (epilogue body) := by
  obtain ⟨shaped, abi⟩ := finish_wrapper_shape entry stack pc running image granted stored
  exact ⟨_, shaped, abi⟩

theorem finish_refusal {s : Invocation} {body : State} (entry : Entry s)
    (stack : body.sp = (frameRegion s).base)
    (pc : body.pc = restoreEntry s.cpu.pc) (running : body.status = .Running)
    (image : Loaded s.cpu.pc body.mem) (framed : CellsWithin (frameRegion s) s.cpu.mem body.mem)
    (stored : StackSaved s.cpu body.mem) :
    ∃ trace, WrapperSteps s.cpu.pc 7 trace body (epilogue body) ∧ FinalABI s (epilogue body) := by
  have granted : StackReadable body.mem body.sp := by
    intro offset within
    rw [stack]
    exact framed.readable _ _ (entry.frameRead offset within)
  exact finish_wrapper entry stack pc running image granted stored

def PublishResult (s : Invocation) (state : State) (declared : Nat) : Prop :=
  state.readReg64 .x0 = 0#64 ∧ state.mem.read64 (s.outputBase + 8#64) = 24#64 ∧
    state.mem.read64 (s.outputBase + 16#64) = BitVec.ofNat 64 declared

private theorem publish_range {s : Invocation} (e : Entry s) {declared : Nat}
    (capacity : 24 + declared ≤ s.capacity) (offset : Nat) (inside : offset < 16) :
    ByteIn (outputRegion s) ((s.outputBase + 8#64) + BitVec.ofNat 64 offset) := by
  refine ⟨8 + offset, ?_, ?_⟩
  · change 8 + offset < s.outputExtent
    have room := e.capacityFits
    omega
  · rw [BitVec.ofNat_add, BitVec.add_assoc]
    rfl

private theorem output_image_apart {s : Invocation} (e : Entry s) {declared : Nat}
    (capacity : 24 + declared ≤ s.capacity) : OutputCodeSeparate s.cpu.pc (s.outputBase + 8#64) := by
  intro site lane within offset outside same
  have code : ByteIn (wrapperRegion s)
      (s.cpu.pc + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane) := by
    refine ⟨4 * site.val + lane, ?_, ?_⟩
    · change 4 * site.val + lane < 4 * Image.arm64Words.length
      have i := site.isLt
      omega
    · rw [BitVec.ofNat_add, BitVec.add_assoc]
      rfl
  have output := publish_range e capacity offset outside
  exact bytes_disjoint (e.valid _ (by simp)) (e.valid _ (by simp [immutableRegions]))
    (e.outputSeparate _ (by simp [immutableRegions])) (same ▸ output) code

theorem block_result_count {s : Invocation} {body state : State} {declared used : Nat}
    (entry : Entry s) (returned : BlockReturn s state body declared used) :
    body.mem.read64 (body.sp + 120#64) = BitVec.ofNat 64 declared := by
  rw [block_return_sp returned]
  have word := block_keeps_stack_word entry returned (offset := 120) (by decide)
  have memory := (span_layout s.cpu.pc state).2.2.2
  rw [returned.before.stack] at memory
  exact word.trans (memory.trans returned.before.length)

theorem publish_block_shape {s : Invocation} {state body : State} {declared used : Nat}
    (entry : Entry s) (returned : BlockReturn s state body declared used)
    (zero : body.readReg64 .x0 = 0#64)
    (image : Loaded s.cpu.pc (calledBlock s.cpu.pc state).mem) :
    let recorded := countResult s.cpu.pc (decoderDispatch s.cpu.pc body)
    Shaped s.cpu.pc (callerAddresses s) [31, 32, 33, 34, 35, 36] body recorded ∧
      Loaded s.cpu.pc recorded.mem ∧ PublishResult s recorded declared ∧
      recorded.mem = (body.mem.write64 (s.outputBase + 8#64) 24).write64
        (s.outputBase + 16#64) (BitVec.ofNat 64 declared) := by
  let base := s.cpu.pc
  let dispatch := decoderDispatch base body
  have loaded := block_preserves_wrapper entry returned image
  have status := returned.answer.2.1
  have branch := decoder_dispatch_shape (view := callerAddresses s) loaded status (block_return_pc returned)
  have pc : dispatch.pc = base + 128#64 := by simp [dispatch, decoderDispatch, State.setPC, zero]
  have align : dispatch.spAligned = true := by
    change body.spAligned = true
    exact aligned_body entry (block_return_sp returned)
  have granted := block_preserves_stack_read entry returned 120 (by decide)
  have permission : ∀ address, body.mem.perm address = s.cpu.mem.perm address := fun address =>
    (returned.answer.2.2.2.1 address).trans ((decoder_changes returned.before).perm address)
  have out := block_return_output returned
  have low : dispatch.mem.canWrite (dispatch.readReg64 .x19 + 8#64) 8 = true := by
    change body.mem.canWrite (body.readReg64 .x19 + 8#64) 8 = true
    rw [out]
    exact write_window entry permission (offset := 8) (by have := returned.before.capacity; omega)
  have high : dispatch.mem.canWrite (dispatch.readReg64 .x19 + 8#64 + 8#64) 8 = true := by
    change body.mem.canWrite (body.readReg64 .x19 + 8#64 + 8#64) 8 = true
    rw [out, BitVec.add_assoc, show 8#64 + 8#64 = 16#64 by rfl]
    exact write_window entry permission (offset := 16) (by have := returned.before.capacity; omega)
  have separate : OutputCodeSeparate base (dispatch.readReg64 .x19 + 8#64) := by
    change OutputCodeSeparate base (body.readReg64 .x19 + 8#64)
    rw [out]
    exact output_image_apart entry returned.before.capacity
  have stackView : dispatch.sp = (callerAddresses s).frame := by
    change body.sp = (frameRegion s).base
    exact block_return_sp returned
  obtain ⟨publish, image⟩ := publish_result_shape (s := dispatch) (view := callerAddresses s)
    loaded status pc align granted low high separate stackView out
  have memory : (countResult base dispatch).mem =
      (body.mem.write64 (s.outputBase + 8#64) 24).write64
        (s.outputBase + 16#64) (BitVec.ofNat 64 declared) := by
    rw [count_result_mem]
    change (body.mem.write64 (body.readReg64 .x19 + 8#64) 24).write64
      (body.readReg64 .x19 + 16#64) (body.mem.read64 (body.sp + 120#64)) = _
    rw [out, block_result_count entry returned]
  refine ⟨branch.append publish, image, ⟨(count_result_registers base dispatch).2.2.1, ?_, ?_⟩, memory⟩
  · rw [memory]
    have words := write64_read64_slot (body.mem.write64 (s.outputBase + 8#64) 24) s.outputBase
      (BitVec.ofNat 64 declared) 8 16 (by decide) (by decide) (by decide) (by decide)
    rw [ite_eq_right (by decide : 8 ≠ 16)] at words
    exact words.trans (write64_read64_same _ _ _)
  · rw [memory]
    exact write64_read64_same _ _ _

theorem publish_block {s : Invocation} {state body : State} {declared used : Nat}
    (entry : Entry s) (returned : BlockReturn s state body declared used)
    (zero : body.readReg64 .x0 = 0#64)
    (image : Loaded s.cpu.pc (calledBlock s.cpu.pc state).mem) :
    let recorded := countResult s.cpu.pc (decoderDispatch s.cpu.pc body)
    ∃ events, WrapperSteps s.cpu.pc 6 events body recorded ∧
      Loaded s.cpu.pc recorded.mem ∧ PublishResult s recorded declared ∧
      recorded.mem = (body.mem.write64 (s.outputBase + 8#64) 24).write64
        (s.outputBase + 16#64) (BitVec.ofNat 64 declared) := by
  obtain ⟨shaped, loaded, values, mem⟩ := publish_block_shape entry returned zero image
  exact ⟨_, shaped, loaded, values, mem⟩

end Snappy.Uncompress.ARM64
