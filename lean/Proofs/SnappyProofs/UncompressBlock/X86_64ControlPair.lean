import SnappyProofs.UncompressBlock.X86_64Control

namespace Snappy.UncompressBlock.X86_64

open X86

structure MatchedControl (base : Val) (left right : Cpu) : Prop where
  view : controlView left = controlView right
  publicRax : secretOffsets.contains ((left.rip - base).toNat) = false →
    left.regs.rax = right.regs.rax

theorem MatchedControl.initial {base : Val} {left right : Cpu}
    (entry : eraseMemory left = eraseMemory right) : MatchedControl base left right := by
  have view := congrArg controlView entry
  have rax := congrArg (fun cpu : Cpu => cpu.regs.rax) entry
  exact ⟨view, fun _ => rax⟩

private theorem setRax_self (state : Cpu) : setRax state state.regs.rax = state := by
  cases state
  cases ‹Regs›
  rfl

theorem MatchedControl.step {base : Val} {left right : Cpu} (same : MatchedControl base left right)
    (site : Site) (known : site ∈ sites) (offset : site.offset < 385)
    (location : left.rip = base + BitVec.ofNat 64 site.offset) (running : left.ms = none)
    (reads : payloadAt site.offset = false → SameReadWords site left right.mem) :
    MatchedControl base (X86.step site.instruction left) (X86.step site.instruction right) := by
  let middle := {left with mem := right.mem}
  have middleLive : middle.ms = none := running
  have normalized : right = setRax middle right.regs.rax := controlView_eq same.view
  have position := exact_trace_offset offset location
  have moveRax : controlView (X86.step site.instruction middle) =
      controlView (X86.step site.instruction right) ∧
      (clearAt site.offset = true →
        (X86.step site.instruction middle).regs.rax = (X86.step site.instruction right).regs.rax) := by
    cases hidden : secretOffsets.contains site.offset with
    | true =>
      rw [normalized]
      exact secret_rax_step site known hidden middle right.regs.rax middleLive
    | false =>
      have agrees := same.publicRax (by rwa [position])
      have equal : right = middle := by
        rw [normalized, ← agrees]
        exact setRax_self middle
      rw [equal]
      exact ⟨rfl, fun _ => rfl⟩
  have moveMemory : controlView (X86.step site.instruction left) =
      controlView (X86.step site.instruction middle) := by
    cases payload : payloadAt site.offset with
    | true => exact payload_control site known payload left right.mem running
    | false =>
      have sameView := congrArg controlView (step_same_words site left right.mem known running (reads payload))
      exact sameView
  refine ⟨moveMemory.trans moveRax.1, ?_⟩
  intro nextPublic
  have noCarry : mayCarrySecret site.offset = false := by
    cases carrying : mayCarrySecret site.offset with
    | true =>
      rw [secret_successor site known carrying running location] at nextPublic
      exact nextPublic
    | false => rfl
  have noPayload : payloadAt site.offset = false := by
    cases payload : payloadAt site.offset <;> simp [mayCarrySecret, payload] at noCarry ⊢
  have memoryOnly := congrArg (fun cpu : Cpu => cpu.regs.rax)
    (step_same_words site left right.mem known running (reads noPayload))
  change (X86.step site.instruction left).regs.rax = (X86.step site.instruction middle).regs.rax at memoryOnly
  apply memoryOnly.trans
  cases hidden : secretOffsets.contains site.offset with
  | true =>
    apply moveRax.2
    unfold mayCarrySecret at noCarry
    rw [hidden, noPayload] at noCarry
    cases clears : clearAt site.offset <;> simp [clears] at noCarry ⊢
  | false =>
    have agrees := same.publicRax (by rwa [position])
    have equal : right = middle := by
      rw [normalized, ← agrees]
      exact setRax_self middle
    rw [equal]

end Snappy.UncompressBlock.X86_64
