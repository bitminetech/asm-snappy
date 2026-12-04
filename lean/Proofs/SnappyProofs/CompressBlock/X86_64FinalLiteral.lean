import SnappyProofs.CompressBlock.X86_64FinishGuards
import SnappyProofs.CompressBlock.X86_64Literal

namespace Snappy.CompressBlock.X86_64

open X86 EthLib.Networking.Snappy

def pendingLength (s : Cpu) : Nat := s.regs.r9.toNat - s.regs.r13.toNat

def pendingOutput (s : Cpu) : List UInt8 :=
  if pendingLength s = 0 then []
  else literalHeader (pendingLength s) ++ spanBytes s.mem (literalSource s) (pendingLength s)

set_option maxRecDepth 32768 in
private theorem jump_to_publish {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 703#64) (live : s.ms = none)
    (canonicalOutput : canonical (base + 840#64) = true) :
    ∃ t trace, Prefix base s t 1 trace ∧ t.rip = base + 840#64 ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let site : Site := ⟨703, [0xe9, 0x84, 0, 0, 0], ⟨.jmp (.rel 132), 5⟩⟩
  let t := tableAt s (base + 840#64)
  have linked : siteAt site.offset = some site := by decide +kernel
  have dst : s.rip + BitVec.ofNat 64 5 + (132 : Val) = base + 840#64 := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have canon : canonical (s.rip + BitVec.ofNat 64 5 + (132 : Val)) = true := by rwa [dst]
  have eval : step site.instruction s = t := by
    change step ⟨.jmp (.rel 132), 5⟩ s = _
    rw [directJump_eval s 132 5 live canon, dst]
  have ran := prefix_endpoint (s := s) (m := t) (site := site) linked image pc (by decide)
    live live eval (fun bad => Op.noConfusion bad)
  exact ⟨t, _, ran, rfl, live, rfl, rfl, DataTrace.observation (DataTrace.empty _ _)⟩

theorem finish_pending_literal {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 570#64) (live : s.ms = none)
    (canon : ∀ i < 864, canonical (base + BitVec.ofNat 64 i) = true)
    (max : s.regs.r9.toNat ≤ 65536)
    (dataSeparate : ∀ i < pendingLength s, ∀ j < pendingLength s + 3,
      literalSource s + BitVec.ofNat 64 i ≠ s.regs.r10 + BitVec.ofNat 64 j)
    (codeSeparate : ∀ j < pendingLength s + 3, ∀ i < 864,
      base + BitVec.ofNat 64 i ≠ s.regs.r10 + BitVec.ofNat 64 j) :
    ∃ t n trace, Prefix base s t n trace ∧ n ≤ 8 * pendingLength s + 21 ∧
      t.rip = base + 840#64 ∧ t.ms = none ∧ ImageLoaded base t.mem ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.r10 = s.regs.r10 + BitVec.ofNat 64 (pendingOutput s).length ∧
      WriteSpan s.mem t.mem s.regs.r10 (pendingOutput s) ∧
      DataTrace (ContainsByte (literalSource s) (pendingLength s))
        (ContainsByte s.regs.r10 (pendingOutput s).length) trace ∧
      WrittenSpan trace s.regs.r10 (pendingOutput s).length := by
  obtain ⟨a, first, guarded, aLive, aMem, aRegs, aPC, firstData⟩ := final_literal_guard image pc live (canon _ (by decide))
  have aImage : ImageLoaded base a.mem := by rwa [aMem]
  have count : literalCount a = pendingLength s := by unfold literalCount pendingLength; rw [aRegs]; rfl
  have aDst : a.regs.r10 = s.regs.r10 := by rw [aRegs]; rfl
  have aSrc : literalSource a = literalSource s := by unfold literalSource; rw [aRegs]; rfl
  have aStack : a.regs.rsp = s.regs.rsp := by rw [aRegs]; rfl
  by_cases pending : s.regs.r13.toNat < s.regs.r9.toNat
  · rw [ite_eq_left pending] at aPC
    have positive : pendingLength s ≠ 0 := by unfold pendingLength; omega
    have starts : a.regs.r13.toNat < a.regs.r14.toNat := by rw [aRegs]; exact pending
    have dataApart : ∀ i < literalCount a, ∀ j < literalCount a + 3,
        literalSource a + BitVec.ofNat 64 i ≠ a.regs.r10 + BitVec.ofNat 64 j := by rwa [count, aSrc, aDst]
    have codeApart : ∀ j < literalCount a + 3, ∀ i < 864,
        base + BitVec.ofNat 64 i ≠ a.regs.r10 + BitVec.ofNat 64 j := by rwa [count, aDst]
    obtain ⟨b, steps, second, emitted, cost, bPC, bLive, bImage, bFrame, bDest, bytes, literalTrace, coverage⟩ :=
      emit_literal (offset := 582) (Or.inr (Or.inl rfl)) aImage aPC aLive canon starts
        (by rw [count]; unfold pendingLength; omega) dataApart codeApart
    have output : literalOutput a = pendingOutput s := by
      unfold literalOutput pendingOutput
      rw [count, aSrc, aMem, ite_eq_right positive]
    rw [output, aDst, aMem] at bytes
    rw [output, aDst] at bDest
    rw [count] at cost
    obtain ⟨t, third, done, tPC, tLive, tMem, tRegs, jumpData⟩ := jump_to_publish bImage bPC bLive (canon _ (by decide))
    have tImage : ImageLoaded base t.mem := by rwa [tMem]
    have bSP : b.regs.rsp = a.regs.rsp := by
      change (payloadSaved b.regs).rsp = (payloadSaved a.regs).rsp
      exact congrArg Regs.rsp bFrame
    refine ⟨t, _, first ++ (second ++ third), guarded.append (emitted.append done), by omega, tPC, tLive, tImage,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [tRegs, bSP, aStack]
    · rwa [tRegs]
    · rwa [tMem]
    · rw [count, aSrc, aDst, output] at literalTrace
      exact (firstData.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)).append
        (literalTrace.append (jumpData.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)))
    · rw [aDst, output] at coverage
      exact coverage.followed.prepend
  · rw [ite_eq_right pending] at aPC
    have noBytes : pendingLength s = 0 := by unfold pendingLength; omega
    simp only [pendingOutput, noBytes, ite_true, List.length_nil]
    refine ⟨a, 3, first, guarded, by omega, aPC, aLive, aImage, aStack, ?_, ?_, firstData.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim), WrittenSpan.zero _ _⟩
    · simp [aDst]
    · rw [aMem]
      exact WriteSpan.nil _ _

end Snappy.CompressBlock.X86_64
