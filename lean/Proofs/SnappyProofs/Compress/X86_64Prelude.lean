import SnappyProofs.Compress.X86_64Front
import SnappyProofs.Compress.X86_64Expected

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access)

set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

def Placement.required (p : Placement) : Nat := 24 + SnappyReference.blockBound p.input.size

def guardedPC (p : Placement) : Val :=
  match refused p with
  | some .tooLarge => p.code + 243#64
  | some _ => p.code + 236#64
  | none => p.code + 102#64

def lengthTrace (p : Placement) : List Access :=
  [.fetch (p.code + 32) 5, .retire (p.code + 37),
   .fetch (p.code + 37) 3, .retire (p.code + 40), .fetch (p.code + 40) 6,
   .retire (if 2 ^ 32 ≤ p.input.size then p.code + 243#64 else p.code + 46#64)]

def scratchTrace (p : Placement) : List Access :=
  [.fetch (p.code + 46) 8, .read p.scratch 8, .retire (p.code + 54), .fetch (p.code + 54) 6,
   .retire (if p.scratchCapacity < 32776 then p.code + 236#64 else p.code + 60#64)]

def sizingTrace (p : Placement) : List Access :=
  [.fetch (p.code + 60) 5, .retire (p.code + 65), .fetch (p.code + 65) 4,
   .retire (p.code + 69), .fetch (p.code + 69) 4, .retire (p.code + 73)]

def guardedTrace (p : Placement) : List Access :=
  frontTrace p ++ lengthTrace p ++
    if 2 ^ 32 ≤ p.input.size then []
    else scratchTrace p ++ if p.scratchCapacity < 32776 then []
      else sizingTrace p ++ outputGateTrace p.code p.target p.outputCapacity (guardedPC p)

theorem replay_prelude {s : Invocation} (entry : Entry s) :
    ∃ t steps, Path s.place.code s.cpu t steps (guardedTrace s.place) ∧
      steps ≤ 27 ∧ t.rip = guardedPC s.place ∧ FrontState s t := by
  obtain ⟨a, front, aPC, aState⟩ := replay_front entry
  obtain ⟨b, tr₁, checked, bLive, bMem, bRegs, bPC, bTrace⟩ := replay_length_gate
    (aState.image entry) aState.live aPC (entry.wrapper_target (i := 243) (by decide))
  have bState := aState.withRegs bLive bMem (fun r x _ => by rw [bRegs]; cases r <;> first | contradiction | rfl)
  have lengthEvents : tr₁ = lengthTrace s.place := by rw [bTrace, bPC, aState.count]; rfl
  rw [lengthEvents] at checked
  rw [aState.count] at bPC
  have starting := front.append checked
  by_cases long : 2 ^ 32 ≤ s.place.input.size
  · have atRefusal : b.rip = s.place.code + 243#64 := by simpa [long] using bPC
    refine ⟨b, 15, ?_, by decide, ?_, bState⟩
    · simpa [guardedTrace, long] using starting
    · simpa [guardedPC, refused, long] using atRefusal
  · have atScratch : b.rip = s.place.code + 46#64 := by simpa [long] using bPC
    obtain ⟨c, tr₂, workspace, cLive, cMem, cRegs, cPC, cTrace⟩ := replay_scratch_gate
      (bState.image entry) bState.live atScratch (entry.wrapper_target (i := 236) (by decide))
    have cState := bState.withRegs cLive cMem (fun r _ _ => congrArg (fun regs => regs.get r) cRegs)
    have sizedScratch : (b.mem.readSize .q b.regs.r13).toNat = s.place.scratchCapacity := by
      rw [bState.memory, bState.scratch, saved_scratch_word entry]
    have scratchEvents : tr₂ = scratchTrace s.place := by rw [cTrace, bState.scratch, cPC, sizedScratch]; rfl
    rw [scratchEvents] at workspace
    rw [sizedScratch] at cPC
    have guarded := starting.append workspace
    by_cases short : s.place.scratchCapacity < 32776
    · have atRefusal : c.rip = s.place.code + 236#64 := by simpa [short] using cPC
      refine ⟨c, 17, ?_, by decide, ?_, cState⟩
      · simpa [guardedTrace, long, short, List.append_assoc] using guarded
      · simpa [guardedPC, refused, long, short] using atRefusal
    · have atSizing : c.rip = s.place.code + 60#64 := by simpa [short] using cPC
      have fits : c.regs.r12.toNat < 2 ^ 32 := by rw [cState.count]; omega
      obtain ⟨d, tr₃, sized, dPC, dLive, dMem, dRegs, dTrace⟩ :=
        replay_sizing (cState.image entry) atSizing cLive fits
      have dState := cState.withRegs dLive dMem (fun r x _ => by rw [dRegs]; cases r <;> first | contradiction | rfl)
      have expectedAx : d.regs.rax = d.regs.r12 / 6#64 := by rw [dRegs]; rfl
      have limit : d.regs.r12.toNat < 2 ^ 32 := by rw [dState.count]; exact Nat.lt_of_not_ge long
      have sizeTrace : tr₃ = sizingTrace s.place := dTrace
      rw [sizeTrace] at sized
      obtain ⟨e, n, output, count, answer⟩ := replay_output_gate (dState.image entry) dLive dPC
        (entry.wrapper_target (i := 236) (by decide)) expectedAx limit
      have eState := dState.withRegs answer.live answer.memory (fun r x y => by
        rw [answer.regs]; cases r <;> first | contradiction | rfl)
      have capacity : (d.mem.readSize .q d.regs.r14).toNat = s.place.outputCapacity := by
        rw [dState.memory, dState.output, saved_output_word entry]
      have arrival : e.rip = guardedPC s.place := by
        rw [answer.pc, capacity, dState.count]
        simp [guardedPC, refused, long, short]
        split <;> rfl
      rw [capacity, dState.output, arrival] at output
      refine ⟨e, 20 + n, ?_, by omega, arrival, eState⟩
      simpa [guardedTrace, long, short, List.append_assoc] using
        (guarded.append sized).append output

end Snappy.Compress.X86_64
