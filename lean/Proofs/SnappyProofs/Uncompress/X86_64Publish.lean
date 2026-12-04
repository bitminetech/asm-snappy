import SnappyProofs.Uncompress.X86_64DecoderReturn
import SnappyProofs.Uncompress.X86_64RestoreReplay

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Site containsOffset distinctAddresses readAfterStore)
open Snappy.GetUncompressedLength.X86_64 (WordDisjoint readOtherWord validSubregion containsTrans readWordOfBytes)

def decoderDecision (cpu : Cpu) : Cpu :=
  step skipOnDecoderError (step Snappy.GetUncompressedLength.X86_64.testStatus cpu)

def decoderCheckTrace (cpu : Cpu) : List (List Access) :=
  let test := Snappy.GetUncompressedLength.X86_64.testStatus
  [observes test test.len cpu, observes skipOnDecoderError skipOnDecoderError.len (step test cpu)]

set_option maxHeartbeats 1800000 in
theorem replay_decoder_check {base : Val} {cpu : Cpu} (live : cpu.ms = none)
    (pc : cpu.rip = base + 106#64) (image : ImageLoaded base cpu.mem)
    (target : canonical (cpu.rip + 31#64) = true) :
    let result := decoderDecision cpu
    Path base (decoderCheckTrace cpu) cpu result ∧ result.ms = none ∧
      result.rip = base + (if cpu.regs.rax = 0#64 then 111#64 else 137#64) ∧
      result.regs = cpu.regs ∧ result.mem = cpu.mem ∧
      Snappy.GetUncompressedLength.X86_64.sameMachineFrame cpu result := by
  let test := Snappy.GetUncompressedLength.X86_64.testStatus
  have jump : canonical (cpu.rip + 3#64 + 2#64 + 26#64) = true := by simpa [BitVec.add_assoc] using target
  have testEffect := Snappy.GetUncompressedLength.X86_64.testStatus_effect cpu live
  have testLive : (step test cpu).ms = none := by change (step _ _).ms = none; rw [testEffect]; exact live
  have testMem : (step test cpu).mem = cpu.mem := by change (step _ _).mem = _; rw [testEffect]; rfl
  have testPC : (step test cpu).rip = base + 109#64 := by
    change (step _ _).rip = _
    rw [testEffect]
    simp [Cpu.setRip, pc, BitVec.add_assoc]
  have checked := branch_on_status cpu 26#64 live jump
  have state : decoderDecision cpu =
      ((cpu.undefBit.2).setFlags (Flags.logic .q cpu.regs.rax cpu.undefBit.1 cpu.flags)).setRip
        (if cpu.regs.rax = 0#64 then cpu.rip + 5#64 else cpu.rip + 3#64 + 2#64 + 26#64) := checked
  have liveNext : (decoderDecision cpu).ms = none := by rw [state]; exact live
  refine ⟨.step (retireAt checked_control.2.2.2.2.2.2.2.2.2.1 image pc live testLive rfl)
    (.step (retireAt checked_control.2.2.2.2.2.2.2.2.2.2.1 (testMem.symm ▸ image) testPC testLive liveNext rfl)
      (.done _)), liveNext, ?_, ?_, ?_, status_machine_frame cpu 26#64 live jump⟩
  · rw [state]
    simp [Cpu.setRip, pc, BitVec.add_assoc]
    split <;> rfl
  · rw [state]; rfl
  · rw [state]; rfl

theorem header_word_in_output {s : Invocation} (entry : Entry s) {offset : Nat}
    (within : offset + 8 ≤ 24) (capacity : 24 ≤ s.place.capacity) :
    s.place.outputRegion.contains (s.place.output + BitVec.ofNat 64 offset) 8 :=
  containsOffset entry.outputValid (by change offset + 8 ≤ max 8 s.place.capacity; omega) (by decide)

theorem output_word_outside_stack {s : Invocation} (entry : Entry s)
    {stackOffset outputOffset : Nat}
    (stackWithin : stackOffset + 8 ≤ 56) (outputWithin : outputOffset + 8 ≤ 24)
    (capacity : 24 ≤ s.place.capacity) :
    WordDisjoint (s.place.slot stackOffset) (s.place.output + BitVec.ofNat 64 outputOffset) := by
  intro i hi j hj same
  have outputAt := header_word_in_output entry outputWithin capacity
  have valid := validSubregion (inner := ⟨s.place.output + BitVec.ofNat 64 outputOffset, 8⟩) entry.outputValid outputAt
  have there := containsTrans outputAt
    (containsOffset valid (offset := j) (width := 1) (by change j + 1 ≤ 8; omega) (by decide))
  have here := stack_access entry (offset := stackOffset+i) (width := 1) (by omega) (by decide)
  rw [← slot_add] at here
  exact distinctAddresses (entry.stackSeparate _ (by simp)) here (same ▸ there)

theorem header_store_keeps_image {s : Invocation} (entry : Entry s) {memory : Mem}
    (image : ImageLoaded s.place.code memory) (offset : Nat) (within : offset + 8 ≤ 24)
    (capacity : 24 ≤ s.place.capacity) (value : Val) :
    ImageLoaded s.place.code (memory.writeSize .q (s.place.output + BitVec.ofNat 64 offset) value) := by
  intro site located
  apply Eq.trans _ (image site located)
  unfold Site.bytesAt
  apply List.map_congr_left
  intro lane present
  have width := List.mem_range.mp present
  have endWord := (siteFits site located).1
  congr 1
  apply readAfterStore
  intro written laneFit equal
  change written < 8 at laneFit
  have output := header_word_in_output entry within capacity
  have grants := validSubregion (inner := ⟨s.place.output + BitVec.ofNat 64 offset, 8⟩) entry.outputValid output
  have op := containsTrans output
    (containsOffset grants (offset := written) (width := 1) (by change written + 1 ≤ 8; omega) (by decide))
  have fetched := containsOffset entry.layout.wrapperValid (offset := site.offset + lane) (width := 1)
    (by change site.offset + lane + 1 ≤ 143; omega) (by decide)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at fetched
  exact distinctAddresses (entry.outputSeparate s.place.wrapperCode (by simp)) (equal.symm ▸ op) fetched

end Snappy.Uncompress.X86_64
